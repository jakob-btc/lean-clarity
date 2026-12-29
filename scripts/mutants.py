#!/usr/bin/env python3
"""Plant bugs and confirm the checks notice them.

A contract bug must break a proof. An interpreter or parser bug must break the comparison with what the
official VM recorded (run scripts/compare.sh first). Each bug goes into its own temporary copy of the repository.

usage: mutants.py [parallel jobs] [part of a name …]
"""
import os, pathlib, subprocess, sys, tempfile
from concurrent.futures import ThreadPoolExecutor

ROOT = pathlib.Path(__file__).resolve().parent.parent
EVAL, BUILTINS, PARSE, CHECK, CURVES, BITCOIN, CONSENSUS, SYNTAX, EXPLORE, PAYMENTS, PROVE = (
    f"Clarity/{n}.lean" for n in ("Eval", "Builtins", "Parse", "Check", "Curves", "Bitcoin", "Consensus", "Syntax", "Explore", "Payments", "Prove"))

BANK, COIN, OWNED, SPLIT, MARKET, VAULT = (f"Examples/{n}.clar" for n in ("bank", "coin", "owned", "split", "market", "vault"))

# name, file, old text, new text (first occurrence after the anchor), anchor
CONTRACT = [
    ("bank: a withdrawal leaves the balance", BANK, "(- balance amount)", "balance", "(define-public (withdraw"),
    ("bank: a withdrawal leaves the total", BANK, "(- (var-get total) amount)", "(var-get total)", ""),
    ("bank: a deposit is counted twice", BANK, "(+ (var-get total) amount)", "(+ (var-get total) amount amount)", ""),
    ("bank: the depositor pays another user", BANK, "tx-sender current-contract", "tx-sender 'SP000000000000000000002Q6VF78", ""),
    ("coin: anyone may move anyone's coins", COIN, "(asserts! (is-eq tx-sender sender) ERR_NOT_OWNER)", "true", ""),
    ("coin: a transfer that failed looks like one that succeeded", COIN, "(try! (ft-transfer? coin amount sender recipient))", "(is-ok (ft-transfer? coin amount sender recipient))", ""),
    ("coin: a transfer moves one coin less", COIN, "(ft-transfer? coin amount sender", "(ft-transfer? coin (- amount u1) sender", ""),
    ("coin: a transfer also mints", COIN, "(match memo note (print note) 0x)", "(try! (ft-mint? coin u1 recipient))", ""),
    ("coin: the balance of another account is reported", COIN, "(ok (ft-get-balance coin who))", "(ok (ft-get-balance coin tx-sender))", ""),
    ("coin: the supply is wrong", COIN, "(ok (ft-get-supply coin))", "(ok u0)", ""),
    ("coin: the name is an error", COIN, '(ok "Coin")', "(err u1)", ""),
    ("owned: anyone may set the fee", OWNED, "(try! (check-is-owner contract-caller))", "true", ""),
    ("owned: the owner check comes too late", OWNED, "(begin\n    (try!", "(begin (var-set fee u0)\n    (try!", ""),
    ("owned: the owner is not compared", OWNED, "(is-eq who (var-get owner))", "true", ""),
    ("split: the second payment comes from the bank", SPLIT, "(contract-call? .coin transfer amount tx-sender second none)", "(contract-call? .bank withdraw amount)", ""),
    ("market: the market is paid instead of the seller", MARKET, "(stx-transfer? (get price listing) tx-sender (get seller listing))", "(stx-transfer? (get price listing) tx-sender current-contract)", ""),
    ("market: a sold item stays listed", MARKET, "(map-delete listings id)", "true", "(define-public (buy"),
    ("market: anyone may cancel a listing", MARKET, "(asserts! (is-eq tx-sender (get seller listing)) ERR_SELLER)", "true", ""),
    ("market: an item is listed without handing it over", MARKET, "(try! (nft-transfer? item id tx-sender current-contract))", "true", "(define-public (offer"),
    ("market: every item sells for the same price", MARKET, "(try! (stx-transfer? (get price listing)", "(try! (stx-transfer? u1", ""),
    ("vault: a deposit is counted but not paid", VAULT, "(try! (stx-transfer? amount tx-sender current-contract))", "true", ""),
    ("vault: a withdrawal leaves the total", VAULT, "(- (var-get total) amount)", "(var-get total)", ""),
    ("vault: a withdrawal pays more than it takes off", VAULT, "(try! (as-contract? ((with-stx amount))\n      (try! (stx-transfer? amount", "(try! (as-contract? ((with-stx (* u2 amount)))\n      (try! (stx-transfer? (* u2 amount)", ""),
]
# Harmless changes that the proofs must survive.
CONTROLS = [
    ("control: a different error code", BANK, "u200", "u201", ""),
    # the subtraction further down then aborts instead
    ("control: no check of the balance", BANK, "(asserts! (>= balance amount) ERR_BALANCE)", "true", ""),
]

# At least one for each kind of behaviour that the model must share with the VM.
MODEL = [
    ("addition wraps around", "if a + b ≤ maxUint then .ok (a + b) s else .abort .overflow s", ".ok ((a + b) % (maxUint + 1)) s", ""),
    ("a private call undoes its changes on an error", "| .priv => .ok v s'", "| .priv => match v with | .err _ => .ok v s | _ => .ok v s'", "def finish"),
    ("a called contract sees the original caller", "{ sender := ctx.sender, caller := ctx.self, self := p }", "{ sender := ctx.sender, caller := ctx.caller, self := p }", "def callee"),
    ("an early exit inside as-contract? undoes its changes", "fun s'' => .ret v s''", "fun _ => .ret v s", "def closeAsContract"),
    ("minting zero succeeds", "if a = 0 then .ok (.err (.uint 1)) s", "if a = 0 then .ok (.ok (.bool true)) s", "| .ftMint t"),
    ("unwrap-panic returns early instead of aborting", ".abort .unwrapPanic s", ".ret .none s", "| .unwrapPanic, [.none]"),
    ("a trait call keeps the caller", "h.call true ctx p f vs s", "h.call true { ctx with self := ctx.caller } p f vs s", "| .callTrait x t f args, s"),
    ("map stops at the first error", "(mapVals h ctx f rest s).bind fun vs s => .ok (v :: vs) s", "match v with | .err _ => .ok [v] s | _ => (mapVals h ctx f rest s).bind fun vs s => .ok (v :: vs) s", "def mapVals"),
    ("an allowance ignores burns", ".move src ctx.self t a)", ")", "| .ftBurn t"),
    ("division rounds up", "(a / b) s", "((a + b - 1) / b) s", ""),
    ("subtraction stops at zero", "if b ≤ a then .ok (a - b) s else .abort .underflow s", ".ok (a - b) s", ""),
    ("a failed public call keeps its changes", "| .err _ => .ok v s\n", "| .err _ => .ok v s'\n", "def finish"),
    ("a read-only call keeps its changes", "| .readOnly => .ok v s\n", "| .readOnly => .ok v s'\n", "def finish"),
    ("allowances are never exceeded", "if limit < total then some i", "if false then some i", "def violation"),
    ("transfer to oneself succeeds", "else if src = dst then .ok (.err (.uint 2)) s", "else if false then .ok (.err (.uint 2)) s", ""),
    ("try! ignores errors", "| .err v => .ret (.err v) s", "| .err v => .ok v s", "| .tryE e, s"),
    ("buff-to-uint-be reads little-endian", "bs.foldl (256 * · + ·) 0", "bs.reverse.foldl (256 * · + ·) 0", ""),
    ("deployment skips top-level expressions", "[] e s).bind fun v s =>", "[] e s).bind fun v t => let s := (match n with | some _ => t | none => s);", "def deploy"),
    ("as-contract? keeps the original sender", "{ ctx with sender := ctx.self, caller := ctx.self }", "{ ctx with caller := ctx.self }", ""),
    ("a supply cap is ignored", "decide (cap < n)", "false", "def overCap"),
    ("anyone may send another's STX", "else if src ≠ ctx.sender then .ok (.err (.uint 4)) s", "else if false then .ok (.err (.uint 4)) s", "| .stxTransfer,"),
    ("an STX transfer checks the balance first", "if a = 0 then .ok (.err (.uint 3)) s\n    else if src = dst", "if s.stx src < a then .ok (.err (.uint 1)) s else if a = 0 then .ok (.err (.uint 3)) s\n    else if src = dst", "| .stxTransfer,"),
    ("STX burned does not count against an allowance", ".moveStx src a)", ")", "| .stxBurn,"),
    ("STX that left is not added up", "a + stxTotal owner rest", "stxTotal owner [] + a", "def stxTotal"),
    ("an NFT moves whoever owns it", "if p = src then .ok (.ok (.bool true)) ((s.setNft ctx.self t i (some dst))", "if true then .ok (.ok (.bool true)) ((s.setNft ctx.self t i (some dst))", "| .nftTransfer t u,"),
    ("minting an NFT twice succeeds", "| some _ => .ok (.err (.uint 1)) s", "| some _ => .ok (.ok (.bool true)) s", "| .nftMint t u,"),
    ("restrict-assets? watches the sender", "closeAsContract o as s", "closeAsContract ctx.sender as s", "| .restrict o ks es body, s"),
    ("as-contract keeps the original caller", "{ ctx with sender := ctx.self, caller := ctx.self }", "{ ctx with sender := ctx.self }", "| .asSelf body, s"),
    ("unwrap! runs its fallback only when it's needed", "(eval h ctx env o s).bind fun t s =>", "(match v with | .ok _ | .some _ => (Out.ok v s : Out Value) | _ => eval h ctx env o s).bind fun t s =>", "| .unwrapE e o, s"),
    ("unwrap-err! runs its fallback only when it's needed", "(eval h ctx env o s).bind fun t s =>", "(match v with | .err _ => (Out.ok v s : Out Value) | _ => eval h ctx env o s).bind fun t s =>", "| .unwrapErrE e o, s"),
    ("a contract can call itself through a trait", "if p = ctx.self then .abort .check s else", "", "| .callTrait x t f args, s"),
    ("a variable takes a value of any type", "if t.holds v = true then", "if true then", "| .varSet n t, [v]"),
    ("map-get? takes a key of any type", "if t.holds k = true then", "if true then", "| .mapGet n t, [k]"),
    ("map-set takes a key of any type", "t.holds k = true ∧ ", "", "| .mapSet n t u, [k, v]"),
    ("map-set takes a value of any type", " ∧ u.holds v = true", "", "| .mapSet n t u, [k, v]"),
    ("map-insert takes a key of any type", "t.holds k = true ∧ ", "", "| .mapInsert n t u, [k, v]"),
    ("map-insert takes a value of any type", " ∧ u.holds v = true", "", "| .mapInsert n t u, [k, v]"),
    ("map-delete takes a key of any type", "if t.holds k = true then", "if true then", "| .mapDelete n t, [k]"),
    ("nft-get-owner? takes an identifier of any type", "if u.holds i = true then", "if true then", "| .nftOwner "),
    ("nft-mint? takes an identifier of any type", "if u.holds i = true then", "if true then", "| .nftMint "),
    ("nft-transfer? takes an identifier of any type", "if u.holds i = true then", "if true then", "| .nftTransfer "),
    ("nft-burn? takes an identifier of any type", "if u.holds i = true then", "if true then", "| .nftBurn "),
    ("a call takes arguments of any type", "if takes fd.types args = true then", "if true then", "def callN"),
    ("a contract that doesn't fit a trait is called", "| .differs => .abort .check s", "| .differs => r", "def Fit.close"),
    ("a result that doesn't fit a trait is returned", "if t.holds v = true then .ok v s", "if true then .ok v s", "def Fit.close"),
    ("tokens moved in a transaction are never too many", "decide (maxUint < movedTotal", "decide (maxUint * maxUint < movedTotal", "def tooMuchMoved"),
    ("a contract sees the block it runs in", "if h < s.height then", "if h ≤ s.height then", "def aboutBlock"),
    ("a burn leaves the supply of STX", ".setStxSupply (s.stxSupply - a)", ".setStxSupply s.stxSupply", "| .stxBurn,"),
    ("filter keeps what it should drop", "if b = true then v :: vs else vs", "if b = false then v :: vs else vs", "def filterVals"),
]
BUILTIN = [
    ("to-uint takes a negative number", "if 0 ≤ i then .value (.uint i.toNat) else .error .underflow", ".value (.uint i.toNat)", ""),
    ("shifts go past 127", "(a * 2 ^ (n % 128) % 2 ^ 128)", "(a * 2 ^ (n % 129) % 2 ^ 128)", "| .shiftLeft, [.uint a"),
    ("slice? allows an empty piece at the end", "i < vs.length ∧ j", "i ≤ vs.length ∧ j", "| .slice,"),
    ("numbers are hashed highest byte first", "some (Hash.toBytesLE 16 n)", "some (Hash.toBytesBE 16 n)", "def hashInput"),
    ("replace-at? takes an empty buffer", "else .error .check", "else .value .none", "| .replaceAt,"),
    ("a key is looked at before the signature", "decide (64 ≤ b.length ∧ b.getD 64 0 ≤ 3)", "true", "| .signed k1,"),
    ("any text can be a token's name", "if isTokenName t = true then", "if true then", "| .tokenName,"),
    ("a principal of the wrong network is accepted", "if v ∈ versions then", "if true then", "| .construct versions,"),
    ("a list is serialized without its length", "11 :: Hash.toBytesBE 4 vs.length ++", "11 ::", "def Value.serialize"),
]

# That `impl-trait` counts can't show in a recording: the VM checks it at deployment as strictly as at a call. `Tests.lean` has it.
FITTING = [
    ("a trait's private function is called", "if fd.kind = .priv then .differs else", "", "def World.fit"),
    ("a trait's parameters are compared the wrong way round", "Shape.takesAll fd.types asked", "Shape.takesAll asked fd.types", "def World.fit"),
    ("a trait's list may be longer than the function takes", "decide (n ≤ m) && a.takes b", "a.takes b", "def Shape.takes "),
    ("a result may be a longer list than the trait says", "decide (vs.length ≤ n) && t.holdsAll vs", "t.holdsAll vs", "def Shape.holds "),
    ("a contract isn't a trait's result", "| .trait _, .principal (.contract ..) => true\n", "", "def Shape.holds "),
]
SIGNATURES = [
    ("secp256k1-verify takes the upper half", "decide (s ≤ k1.n / 2) && ", "", "def k1Verify"),
    ("the recovery id's second bit is ignored", "if id < 2 then r else r + c.n", "r", "def recover"),
    ("a secp256r1 key can't start with 5", "| 5 :: x", "| 7 :: x", "def r1Verify"),
    ("Ed25519 takes a signature that isn't reduced", "Ed.l ≤ s || ", "", "def edVerify"),
]
TRANSACTIONS = [
    ("numbers may be longer than needed", "if least ≤ ofBytesLE x then", "if true then", "def varInt"),
    ("the id covers the witnesses", "version ++ core ++ lockTime", "tx", "def transaction"),
    ("a long script is returned", "if 1024 < script.length", "if 1025 < script.length", "def txOutput"),
    ("any node may be its own sibling", "if copy != decide (sibling = node) || copy && (row % 2 == 0 || index != row - 1) then false else", "", "def climb"),
]
READING = [
    ("a contract's name may be longer", "cs.length ≤ 40", "cs.length ≤ 41", ""),
    ("a field's name has to be shorter", "cs.length ≤ 128", "cs.length ≤ 127", ""),
    ("a field that is dropped may be nested deeper", "match t.read 32 bs", "match t.read 33 bs", ""),
    ("a field that is dropped may be an empty tuple", "if n = 0 ∨ (fs.map (·.1)).eraseDups.length ≠ n", "if (fs.map (·.1)).eraseDups.length ≠ n", ""),
    ("a missing field goes unnoticed", "if fs.length ≠ names.length ∨ names.any fun n => (lookup fs n).isNone then none", "", ""),
    ("a longer text is accepted", "if s.length ≤ max then some ⟨.ascii s", "if true then some ⟨.ascii s", ""),
    ("bytes left over are ignored", "if r.rest = [] then some r else none", "some r", "def Shape.decode"),
    ("an address loses its leading zeros", "(body.takeWhile (· = 0)).map (fun _ => '0') ++ ", "", "def addressText"),
]

PARSER = [
    ("comments don't count in the order", "before ++ .atom (String.ofList t) :: mid ++ late ++ v :: xs", ".atom (String.ofList t) :: v :: xs", ""),
    ("a trait first in a list is missed in the order", "else refers (.atom f) ++ args", "else f :: args", ""),
    ("a constant that depends on the state is read when it is used", "| _, _ => if g.late.contains n then return .op (.varGet (lateName n)) []", "| _, _ => if g.late.contains n then return .op (if n == \"START\" then .burnHeight else .varGet (lateName n)) []", ""),
    ("the signature runs before the message is looked at", "(.op (.pure (.sized 32)) [← expr g m]) (.op (.pure .k1Recover)", "(← expr g m) (.op (.pure .k1Recover)", ""),
    ("the rest of an allowance runs before its contract is looked at", "return .op (.pure .aContract) [e]", "return e", ""),
    ("capital hex digits read one too low", "c.toNat - 55", "c.toNat - 56", ""),
    ("tabs in strings are dropped", "readStr ('\\t' :: acc) cs", "readStr acc cs", ""),
    ("the last definition is lost", "return (line, x) :: (← readLines", "if (skip cs).isEmpty then return [] else return (line, x) :: (← readLines", ""),
    ("an old as-contract is ignored", "return .asSelf (← body g es)", "body g es", ""),
    ("xor reads as or", '("xor", .bitXor)', '("xor", .bitOr)', ""),
    ("a contract is deployed in the order of its source", "((order (read.map (·.2))).filterMap (xs[·]?))", "xs", ""),
    ("names of later versions are always taken", "decide (a ≤ g.version ∧ g.version ≤ b)", "true", "def Env.has"),
    ("a reserved name can be bound", "if g.reserved n then return refused else expr", "if false then return refused else expr", ""),
    ("extra arguments are dropped", "unless rest.length = k do", "unless true do", ""),
    ("from Clarity 5 on secp256r1-verify still hashes again", "decide (g.version ≤ 4)", "true", ""),
    ("any token name is allowed", "unless isTokenName t do throw", "unless true do throw", "def checkToken"),
    ("fold gives a built-in its arguments the other way round", "(ps.map .atom)⟩)", "(ps.reverse.map .atom)⟩)", "def natives"),
]

CHECKER = [
    ("a contract passed on keeps the first trait", "modify fun g => { g with traits := (key, n) :: g.traits }", "modify fun g => { g with traits := (key, (g.traits.head?.map (·.2)).getD n) :: g.traits }", ""),
    ("a long name is read at deployment as it is now", "readOtherwise t || es.any", "es.any", ""),
    ("a parameter keeps extra fields", "do Ty.merge t a)", "do Ty.join t a)", ""),
    ("a token's identifier isn't compared with its type", "  | .nftMint n _, _ |", "  | .nftMint n _, _ => return .resp .bool .uint\n  |", ""),
    # what `op` does with its arguments and, say, `mapSet` with its key are two layers of the same check, so this drops both
    ("built-ins keep extra fields", "if t.isMixed then throw", "if t.isMixed && a != .never && b != .never && !(match a, b with | .tuple _, .mixed _ => true | _, _ => false) then throw", "def merge"),
    ("tuples with different fields come together", "if t.isMixed then throw", "if false then throw", "def merge"),
    ("contracts passed as traits are compared", "if ts.any Ty.hasTrait then throw", "if false then throw", ""),
    ("map over several lists while deploying", "if hasChanged w c [] e then throw", "if hasChanged w c [] e && false then throw", ""),
]

# What `clarity explore` says must break against the recorded calls.
EXPLORING = [
    ("explore: a contract that isn't the one it was compared with is that one", "if f.holds && a == t then", "if a == t then", "def Path.known"),
    ("sums: a write changes nothing", "subT (addT before new) old", "before", "partial def total"),
    ("sums: what an entry was before still counts", "subT (addT before new) old", "addT before new", "partial def total"),
    ("sums: every sum fits a number", "if h.fits then", "if false then", "partial def callFn"),
    ("sums: a sum is never larger than a number", " || t.hasSum then", " then", "def bounds"),
    ("tests: a long function is taken to pass", "h.test || h.asked", "h.test", "partial def callFn"),
    ("tests: any-call in another contract is a call, too", "if h.sender != sender || h.caller != caller then", "if false then", "partial def run"),
    ("explore: a condition inside another counts the wrong way", "t.given a (!unit) again", "t.given a unit again", "partial def junction"),
    ("explore: a choice counts as all of it", "| .or, ts, false => ts.flatMap fun t => Fact.all", "| .or, ts, _ => ts.flatMap fun t => Fact.all", "partial def Fact.all"),
    ("explore: one way of several is left out", "own ++ apart_ kept", "own ++ (apart_ kept).flatMap (·.map ([·]))", "def Explored.inOrder"),
    ("explore: a step gives the same after a write", "s.args == args && s.log == p.store.log", "s.args == args", "def step (h : Here)"),
    ("explore: a step gives the same for another sender", "&& s.sender == h.sender && s.caller == h.caller", "", "def step (h : Here)"),
    ("explore: a private step writes nothing", "| .priv => value (after h p n q f as) t", "| .priv => value p t", "partial def whole"),
    ("explore: a long value is another one", "g.long.find? (·.2 == t)", "g.long.find? (fun _ => t.size > 0)", "partial def small"),
    ("explore: a field of an option isn't one", "some (.opt ((fieldType f (some t)).getD .nil))", "(fieldType f (some t)).map .opt", "def opType"),
    ("explore: two loops with other functions are the same", 's!"{what} {f}" (if builtin', 'what (if builtin', "partial def loop"),
    ("explore: a built-in in a loop never aborts", "if g.cut || rs.any (·.2 matches .abort _) then gap", "if g.cut then gap", "partial def loop"),
    ("explore: a step calls no other contract", "let open_ := !changesOnly h.w q f cells", "let open_ := false", "partial def after"),
    ("explore: a section is only for calls from outside", "how w k.1 k.2 false", "how w k.1 k.2 true", "partial def exploreAll"),
    ("explore: what moves comes from the recipient", ".act (.move (.ft me t) a src dst)", ".act (.move (.ft me t) a dst src)", "| .ftTransfer t,"),
    ("explore: a loop doesn't count as a step", "{ after h p n h.self f as what with steps := p.steps ++ [n] }", "(after h p n h.self f as what)", "partial def loop"),
    ("explore: a transfer checks the balance before the amount", "both p (zero a) (value · (errT 3)) fun p => both p (eqT src dst) (value · (errT 2)) fun p => both p (ltT (balance p t src) a) (value · (errT 1)) fun p =>", "both p (ltT (balance p t src) a) (value · (errT 1)) fun p => both p (zero a) (value · (errT 3)) fun p => both p (eqT src dst) (value · (errT 2)) fun p =>", "| .ftTransfer t,"),
    ("explore: a transfer doesn't reach the recipient", "(addT (balance p t dst) a)", "(balance p t dst)", "| .ftTransfer t,"),
    ("explore: a burn leaves the supply", "(subT (supply p t) a)", "(supply p t)", "| .ftBurn t,"),
    ("explore: an item goes to the wrong owner", "(someT dst)", "(someT src)", "| .nftTransfer t u,"),
    ("explore: a missing item has another owner", "(value · (errT 1))) (value · (errT 3))", "(value · (errT 1))) (value · (errT 1))", "held (p : Path)"),
    ("explore: anyone may send another's STX", "both p (eqT src h.sender)", "both p yes", "payStx (p : Path)"),
    ("explore: a sum may be too large", "abortIf p (ltT (num maxUint) t) .overflow (value · t)", "value p t", "| .add, a :: r"),
    ("explore: a difference may be negative", "abortIf p (ltT a b) .underflow (value · r)", "value p r", "| .sub, false"),
    ("explore: division by zero", "abortIf p (zero b) .divByZero (value · r)", "value p r", "| .div, false"),
    ("explore: a product fits because it is a number", "if t.head = .op .mul || t.head = .op .pow || t.hasSum then", "if t.hasSum then", "def bounds"),
    ("explore: an unwrapped none is another abort", ".unwrapPanic fun", ".check fun", "| .unwrapPanic, [a]"),
    ("explore: map-insert replaces", "(value · no) fun p", "(fun p => value (p.write (.map me n) k (someT v)) no) fun p", "| .mapInsert n t _"),
    ("explore: map-delete says that it did nothing", "(isSomeT (entry n t k))", "(notT (isSomeT (entry n t k)))", "| .mapDelete n t"),
    ("explore: a write under a key that may be the same is missed", "| none => iteT e v (go rest)", "| none => go rest", "def readCell"),
    ("explore: a read skips the latest write", "if d ≠ c then go rest else", "if d ≠ c || rest.length = 2 then go rest else", "def readCell"),
    ("explore: a condition comes out the other way", ".val (iteT c x y))]", ".val (iteT c y x))]", "def join"),
    ("explore: joined ways forget what they needed", "(iteT c (more pa la quiet) (more pb lb quiet))", "(iteT c yes (more pb lb quiet))", "def join"),
    ("explore: unwrap! runs its fallback only when it's needed", "thenRun (run h b p) fun p u => do\n      guessKind (p.settle t)\n      both p (full (p.settle t)) (fun p => value p (innerT (p.settle t))) (fun p => leave p u)", "both p (full (p.settle t)) (fun p => value p (innerT (p.settle t))) (fun p => thenRun (run h b p) fun p u => leave p u)", "| .unwrapE a b"),
    ("explore: try! goes on after an error", "(fun p => leave p (if t.isResponse", "(fun p => value p (if t.isResponse", "| .tryE a"),
    ("explore: an allowance for STX is never exceeded", "(i, ltT l total)", "(i, no)", "def closeAllowed"),
    ("explore: what isn't covered may leave", "(128, ltT (num 0) total)", "(128, no)", "def closeAllowed"),
    ("explore: a condition is dropped though nothing implies it", "if follows size own (rest.map (·.1)) f.1 then", "if rest.length = 1 || follows size before (rest.map (·.1)) f.1 then", "def Explored.inOrder"),
    ("explore: a comparison is off by one", "if v then [((linear b).add (linear a) (-1)).add { const := 1 } (-1)]", "if v then [((linear b).add (linear a) (-1)).add { const := 2 } (-1)]", "def constraint"),
    ("explore: a field is there if its tuple is", "if a.isResponse = some false then isSomeT a else plain", "isSomeT a", "partial def isSomeT"),
    ("explore: what a public function moved counts though it aborted", "(if k = .priv then q else { q with store := p.store }, End.abort e)", "(q, End.abort e)", "settleAll (k"),
    ("explore: an error keeps what was written", "{ q with store := p.store } (opT .mkErr", "q (opT .mkErr", "settleAll (k"),
    ("explore: storage stays as it was during an unfollowed call", "| .unseen n :: _ => at_ n", "| .unseen _ :: rest => go rest", "def readCell"),
    ("explore: storage stays as it was during a loop", "if cells.contains c then at_ n else go rest", "go rest", "def readCell"),
    ("explore: the supply of STX stays as it was during an unfollowed call", "| .unseen _ => false", "| .unseen _ => true", "| .stxSupply, _"),
    ("explore: a number of an unknown type is small", "if t.type = some .int then [", "if true then [", "def bounds"),
    ("explore: what isn't less is more", "if !isNumber a then [] else if v then [(linear b).add (linear a) (-1)] else [((linear a).add (linear b) (-1)).add { const := 1 } (-1)]", "if !isNumber a then [] else if v then [(linear b).add (linear a) (-1)] else [((linear a).add (linear b) (-1)).add { const := 2 } (-1)]", "| .op .le, [a, b]"),
    ("explore: a quotient is one too low", "Lin.add { const := (n : Int) - 1 } q n", "Lin.add { const := (n : Int) - 2 } q n", "def bounds"),
    ("explore: a remainder is one too low", ".add { const := 1 } (-1)]", ".add { const := 2 } (-1)]", "| some .uint, .op .mod"),
]

# What `clarity post-conditions` suggests must be refused for a recorded call, or differ from the known answers in `Tests.lean`.
PAYING = [
    ("pay: burns don't count", "| .move a x src _ | .burn a x src => out", "| .move a x src _ => out", "partial def bill"),
    ("pay: of two payments of a token only one counts", "tidy (addT x y)", "tidy x", "def Bill.add"),
    ("pay: what only one way pays is left out", "++ only a b ++ only b a", "++ only a b", "def Bill.or"),
    ("pay: what one way pays is paid always", ".sum xs false", ".sum xs true", "def Bill.or"),
    ("pay: an item that one way sends is sent always", ".item i false }", ".item i true }", "def Bill.or"),
    ("pay: of two amounts the smaller one is the limit", "if l.any (t.within ·) then l else l.filter (!·.within t) ++ [t]", "if l.any (·.within t) then l else l.filter (!t.within ·) ++ [t]", "def largest"),
    ("pay: a limit is one too low", "ns.foldl max 0", "ns.foldl max 0 - 1", "def limits"),
    ("pay: one address with two names doesn't add up", "(m + n)", "n", "def limits"),
    ("pay: what a called function pays is left out", "unless part.list.isEmpty do", "unless true do", "partial def bill"),
    ("pay: a called function pays its own arguments' names", "| .input n, _ => (args.lookup n).getD t", "| .input _, _ => t", "partial def T.inPlace"),
    ("pay: a called function finds the storage from before", "readCell { store := { log } }", "readCell { store := {} }", "partial def T.inPlace"),
    ("pay: a loop pays once", "unless s.expr matches .call .. | .callContract .. do throw", "unless true do throw", "partial def bill"),
    ("pay: what isn't followed can be written down", "if ts.any T.isDark then", "if false then", "partial def paymentsWith"),
    ("pay: the caller of a transaction may be a contract", "exploreWith w p f 60000 short direct direct", "exploreWith w p f 60000 short direct", "partial def paymentsWith"),
    ("pay: a larger amount may have no value", ".all a.needs.contains)", ".all fun _ => true)", "def T.within"),
    ("pay: a called function that pays nothing still adds an amount", "num 0 :: ys", "ys", "partial def bill"),
    ("pay: a burn leaves the supply for a called function", ".set .stx .. | .unseen _", ".unseen _", "partial def T.inPlace"),
    ("pay: nobody is told that two payers are one", "| none, some (.principal (.contract ..)) => a != sender", "| none, some (.principal _) => a != sender", "def maybeSame"),
    ("pay: storage never changes", "| .read .. => true\n  | .op o => fromChain o", "| .read .. => false\n  | .op o => fromChain o", "partial def T.changes"),
]

# These must make `clarity prove` call a property proved that is false.
PROVING = [
    ("prove: a property holds after an outside call though it didn't before", "for k in s.known do", "for k in ([] : List Known) do", "def settled"),
    ("prove: a round of a loop needn't keep the properties", "parts := parts ++ needs.filter (!parts.contains ·)", "parts := parts", "def settled"),
    ("prove: nobody calls back for the contract itself", "if own then s.entries.map ({ · with sender := step.sender, during }) else []", "[]", "def Step.runs"),
    ("prove: the deployment isn't looked at", "  let mine := s.known", "  if true then return {}\n  let mine := s.known", "def deployed"),
    ("prove: a deployment changes nothing else", "if log.all own then continue", "if true then continue", "def deployed"),
    ("prove: a trait never leads to a contract that is here", "if q ≠ step.self && (s.w.find q f)", "if false && (s.w.find q f)", "def Step.runs"),
    ("prove: a contract that is being deployed already has its properties", "let s := match x.during with", "let s := match (none : Option Principal) with", "def keepsWith"),
    ("prove: contracts may rely on those that aren't deployed yet", "k.needs.all there.contains && ", "", "def possible"),
    ("prove: time stands still", "let mut out := later s", "let mut out : Verdict := {}", "def prove"),
    ("prove: a property that aborts is fine", "| .val t => [(t, false)] | _ => []", "| .val t => [(t, false)] | _ => [(no, true)]", "def holds"),
    ("prove: nobody has all of a token", "out := { terms := (supply, 1) :: group.map (·, -1) }", "out := { terms := (supply, 1) :: group.map (·, -1), const := -1 }", "def balanceLimits"),
    ("prove: of two numbers that differ, the first is the smaller one", "(if atMost a b then [below a b] else [])", "[below a b]", "def numbersClash"),
    ("prove: a product is below its limit", "const := x * y } :: out", "const := x * y - 1 } :: out", "def limits"),
    ("prove: any number of shares is worth no more than all", "if atMost (out ++ known) x z then", "if true then", "def limits"),
    ("prove: of two products, the first is the smaller one", "if atMost (out ++ known) x y then", "if true then", "def limits"),
    ("prove: a sum is no more than its last part", "if 0 < d then return n + d * (← up.lookup u)", "if 0 < d then return n", "def topOf"),
    ("prove: both sides of an if are worked out", "| .ite | .and | .or => t.args.take 1", "| .ite | .and | .or => t.args", "partial def evaluated"),
    ("prove: a property is applied at a key that is never worked out", ".filter (exists_ known ·.2)", "", "def possible"),
    ("prove: a long function writes nothing", "guard (bodies.all fun (p, e) => (e.writes p).all (!cells.contains ·))", "guard true", "def untouched"),
    ("prove: a long function never acts as its contract", "let own := (bodies.filter (acts 1000 ·.2)).map", "let own := (bodies.filter fun _ => false).map", "def untouched"),
    ("prove: only one side of a choice is tried", "match ← model ((c, true) :: done) with", "match ← model ((c, false) :: done) with", "partial def model"),
    ("prove: no function is looked at twice for what it needs", "if writes.all (!cells.contains ·) && changesOnly w p n writes then none", "if writes.length ≤ 1 then none", "def prove"),
    ("prove: a failed way counts as never taken", "if e matches .abort _ then continue", "if e matches .abort _ | .val _ then continue", "def keepsWith"),
    ("prove: a number that isn't zero is at least two", "[(linear a).add { const := 1 } (-1)]", "[(linear a).add { const := 2 } (-1)]", "def numbersClash"),
    ("prove: what may be missing is there", "| .op .isSome, [m], false => [(l.1, no), (m, lit .none)]", "| .op .isSome, [m], false => [(l.1, no), (m, opT .mkSome [innerT m]), (yes, no)]", "def rules"),
    ("prove: what a call writes doesn't matter", "| .set c .. => !k.cells.contains c", "| .set .. => true", "def Known.same"),
    ("tests: an abort in the test's own code is fine", "| .abort _ => []", "| .abort _ => [(no, true)]", "def passes"),
    ("tests: any-call may be used twice", "(n > 1 ||", "(false ||", "def testAnswer"),
    ("tests: any-call in another function does nothing", "asks fd.body > 0)", "false)", "def testAnswer"),
    ("tests: any-call never changes what the test looks at", "!(writes.all (!cells.contains ·) && changesOnly s.w x.self x.fn writes)", "false", "def testAnswer"),
    ("tests: what holds for each call holds for several", "&& chains s q", "", "def testAnswer"),
    ("tests: what runs in a loop or calls back isn't looked at", "todo := todo ++ also.map some", "todo := todo", "def testAnswer"),
    ("tests: only who runs the test calls back", "[sender, sender']", "[sender]", "def passes"),
    ("tests: they may rely on properties that aren't proved", "{ kept.1 with known }", "{ kept.1 with known := all.filterMap (·.2) }", "def prove "),
    ("tests: STX only moves in calls to contracts that are here", "!cells.contains .stx && ", "", "def testAnswer"),
    ("tests: any-call may be used in restrict-assets?", " | .restrict .. => 0 < asks e", " => 0 < asks e", "partial def asksAs"),
    ("prove: a price that stays the same is a lower one", "l.const < 0 && l.terms.length = 2", "l.const ≤ 0 && l.terms.length = 2", "def limits"),
    ("prove: shares that are taken off are worth more", "return w.add (linear (opT .mul [u, p])) k", "return (w.add (linear (opT .mul [u, p])) k).add { const := 200000000 } (-1)", "def limits"),
    ("sums: one entry may belong to two choices of arguments", "if !(mine.zip unknowns)", "if false && !(mine.zip unknowns)", "def Sum.of"),
    ("sums: what isn't there counts, too", "if (run [.start p]).1.any", "if false && (run [.start p]).1.any", "def Sum.of"),
    ("sums: an entry counts twice", ".ite same (.lit (.bool true))", ".ite (.lit (.bool false)) (.lit (.bool true))", "def lawsOf"),
    ("sums: no two entries are more than a number", "(.op .le [at_ second, .op .sub [.call s.name [], at_ first]])", "(.op .le [.op .add [at_ first, at_ second], .call s.name []])", "def lawsOf"),
    ("sums: the function for one entry may write", "if ends.any (!·.1.store.log.isEmpty) then", "if false then", "def Sum.of"),
    ("sums: some keys belong to no arguments", "!= fd.types.map some then", "!= fd.types.map some && false then", "def Sum.of"),
    ("sums: a sum of sums is zero", "if (reached w everyCall [(p, called)] []).any", "if false && (reached w everyCall [(p, called)] []).any", "def Sum.of"),
    ("sums: a test takes them for zero", "if !q.sums.isEmpty || q.noSum.isSome then return", "if false then return", "def testAnswer"),
    ("prove: a loop at deployment comes before all else", "if mixed then log else", "if false then log else", "def deployed"),
    ("prove: a value that is too long relies on nothing", " || !g.long.isEmpty then return none", " then return none", "def about"),
    ("tests: a contract that isn't here looks at nothing", "if far then all else", "if false then all else", "def testAnswer"),
    ("prove: a sum is below its divisor times the quotient", "(linear d) (k + 1)", "(linear d) k", "def limits"),
]


def planted(folder, file, old, new, anchor):
    text = (folder / file).read_text()
    at = text.index(old, text.index(anchor))
    return text[:at] + new + text[at + len(old):]


def missing(folder, file, old, new, anchor):
    try:
        return not planted(folder, file, old, new, anchor)
    except ValueError:
        return True


def run(kind, name, file, old, new, anchor, folder, target):
    """Plant one bug. `folder` is the Lean project to build, and `target` its library of proofs."""
    with tempfile.TemporaryDirectory(prefix="mutant-") as tmp:
        repo = pathlib.Path(tmp) / "repo"
        subprocess.run(["cp", "-Rc" if sys.platform == "darwin" else "-R", str(ROOT), str(repo)], check=True)
        (repo / folder / file).write_text(planted(repo / folder, file, old, new, anchor))
        if kind == "proof":
            cmd = f"lake build {target}"
        elif kind == "explore":
            # `Tests.lean` tries every small number
            cmd = "lake build Tests | grep -m 1 'Tests.lean.*Expression' | sed 's/^/  S: /'; lake build replay >/dev/null && ls harness/out/*-1.json | xargs -P 4 -n 1 .lake/build/bin/replay --explore"
        elif kind == "pay":
            cmd = "lake build Tests | grep -m 1 'Tests.lean.*Expression' | sed 's/^/  S: /'; lake build replay >/dev/null && ls harness/out/*-1.json | xargs -P 4 -n 1 .lake/build/bin/replay --post-conditions | sed 's/^  BAD /  S: /'"
        elif kind == "prove":
            cmd = "lake build clarity >/dev/null && for d in prove prove/limits prove/calls prove/calls/alone prove/calls/odd prove/helped prove/sums prove/holes prove/holes/lacking prove/holes/early prove/holes/gate prove/holes/back; do .lake/build/bin/clarity prove --runs 0 harness/$d/Clarinet.toml; done | grep -E '^✓ (invariant|test)-false'"
        else:
            cmd = "lake build replay >/dev/null && ls harness/out/*.json | xargs -P 4 -n 2 .lake/build/bin/replay"
        r = subprocess.run([repo / "scripts/lean.sh", "bash", "-c", cmd], capture_output=True, text=True, timeout=600,
                           env={**os.environ, "LEAN_DIR": folder})
        out = r.stdout + r.stderr
        if kind == "proof":
            where = sorted({l.split("Building ")[1].split()[0] for l in out.splitlines() if l.startswith("✖")})
            # A broken build is not a caught bug: a proof file must be what failed, or everything must pass.
            planted_ok = f"{target}.Contracts" not in where and bool(where) == (r.returncode != 0)
        elif kind in ("explore", "pay"):
            where = [l.split(": ", 1)[1][:90] for l in out.splitlines() if l.startswith("  S")][:1]
            planted_ok = bool(where)
        elif kind == "prove":
            where = [l for l in out.splitlines() if l.startswith("✓")][:1]
            planted_ok = bool(where)
        else:
            where = [l for l in out.splitlines() if "mismatches" in l and " 0 mismatches" not in l][:1]
            # A broken build or a crash is not a caught bug either: a comparison must have found a difference, or a broken
            # parser must have refused a contract.
            planted_ok = bool(where) or file == PARSE and "can't replay" in out
        return name, bool(where) if kind == "prove" else r.returncode != 0 or kind in ("explore", "pay") and bool(where), planted_ok, ", ".join(where) or out.strip()[-200:]


def main(proofs, replays=(), folder=".", target="Examples"):
    """Plant every bug. The build must fail for each, except those whose name starts with "control"."""
    jobs = int(sys.argv[1]) if len(sys.argv) > 1 else 4
    work = [("proof", *m) for m in proofs] + [("prove" if n.startswith(("tests:", "sums:")) else {EXPLORE: "explore", PAYMENTS: "pay", PROVE: "prove"}.get(f, "replay"), n, f, *rest) for f, bugs in replays for n, *rest in bugs]
    only = sys.argv[2:] or [""]
    work = [w for w in work if any(part in w[1] for part in only)]
    if gone := [name for _, name, *bug in work if missing(ROOT / folder, *bug)]:
        sys.exit("the text to change is no longer there for: " + "; ".join(gone))
    with ThreadPoolExecutor(jobs) as pool:
        results = list(pool.map(lambda w: run(*w, folder, target), work))
    bad = 0
    for (kind, *_), (name, failed, planted_ok, detail) in zip(work, results):
        want = not name.startswith("control")
        good = failed == want and planted_ok
        bad += not good
        print(f"{'ok ' if good else 'BAD'} {kind:6} {'caught' if failed else 'passed'}  {name}  [{detail}]")
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main(CONTRACT + CONTROLS, ((EVAL, MODEL), (BUILTINS, BUILTIN), (PARSE, PARSER), (CHECK, CHECKER),
                              (CURVES, SIGNATURES), (BITCOIN, TRANSACTIONS), (CONSENSUS, READING), (SYNTAX, FITTING), (EXPLORE, EXPLORING), (PAYMENTS, PAYING), (PROVE, PROVING)))
