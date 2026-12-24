// Random well-typed Clarity contracts. Every expression is made for a type, from the names in scope.
// `full` asks for an expression whose type the checker can work out completely, which `none` alone doesn't have.
import { Cl, privateKeyToPublic, signMessageHashRsv } from "@stacks/transactions";

const U = { k: "uint" }, I = { k: "int" }, B = { k: "bool" }, P = { k: "principal" };
const buff = (n) => ({ k: "buff", n }), ascii = (n) => ({ k: "string-ascii", n }), utf8 = (n) => ({ k: "string-utf8", n });
const opt = (t) => ({ k: "optional", t }), resp = (a, b) => ({ k: "response", a, b }), list = (n, t) => ({ k: "list", n, t }), tuple = (fs) => ({ k: "tuple", fs });
const TEXT = ["buff", "string-ascii", "string-utf8"], WORD = ["uint", "int", "bool", "principal"];
const OPS = resp(B, U); // what moving assets answers

const SIGNED = [1, 2, 3].map((i) => { // the same signatures every time
  const privateKey = String(i).repeat(64) + "01", messageHash = String(i + 3).repeat(64);
  return { hash: "0x" + messageHash, sig: "0x" + signMessageHashRsv({ messageHash, privateKey }), key: "0x" + privateKeyToPublic(privateKey) };
});

export const show = (t) => t.k === "tuple" ? `{ ${t.fs.map(([n, t]) => `${n}: ${show(t)}`).join(", ")} }` : t.k === "list" ? `(list ${t.n} ${show(t.t)})`
  : t.k === "optional" ? `(optional ${show(t.t)})` : t.k === "response" ? `(response ${show(t.a)} ${show(t.b)})` : TEXT.includes(t.k) ? `(${t.k} ${t.n})`
  : t.k === "trait" ? `<${t.name}>` : t.k;
/** Does every value of type `a` have type `b`? */
const fits = (a, b) => a.k === b.k && (a.k === "optional" ? fits(a.t, b.t) : a.k === "response" ? fits(a.a, b.a) && fits(a.b, b.b)
  : a.k === "list" ? a.n <= b.n && fits(a.t, b.t) : a.k === "tuple" ? a.fs.length === b.fs.length && a.fs.every(([n, t], i) => b.fs[i][0] === n && fits(t, b.fs[i][1]))
  : TEXT.includes(a.k) ? a.n <= b.n : true);

export function generator({ rand, pick, upTo }, people) {
  const chance = (p) => rand() < p, int = (n) => Math.floor(rand() * n), times = (n, f) => Array.from({ length: n }, (_, i) => f(i));
  const MAX = 2n ** 128n - 1n, TOP = 2n ** 127n;

  function type(d = 2) {
    const r = rand();
    if (d === 0 || r < 0.55) return pick([U, U, U, I, I, B, P, buff(pick([1, 4, 16, 33])), ascii(pick([1, 5, 40, 151])), utf8(pick([1, 5]))]);
    if (r < 0.67) return opt(type(d - 1));
    if (r < 0.73) return resp(type(d - 1), chance(0.6) ? U : type(d - 1));
    if (r < 0.86) return list(1 + int(5), type(d - 1));
    return tuple(["a", "b", "c", "key", "z-1"].filter(() => chance(0.45)).concat("n").sort().map((n) => [n, type(d - 1)]));
  }

  /** A type whose values may be dropped: the checker wants every response looked at. */
  const loose = (d) => { const t = type(d); return t.k === "response" ? U : t; };

  // values, as arguments of a transaction (`Cl`) and in the source
  const number = (edge) => chance(edge) ? pick([0n, 1n, MAX, MAX - 1n, TOP, TOP - 1n, 2n ** 64n, upTo(MAX)]) : upTo(pick([3n, 20n, 200n]));
  const signed = (edge) => chance(edge) ? pick([0n, -1n, -TOP, TOP - 1n, 2n ** 64n, upTo(MAX) - TOP]) : upTo(40n) - 15n;
  const text = (n, chars) => times(int(Math.min(n, 9) + 1), () => pick([...chars])).join("");
  const ASCII = "aabz 19-", UTF8 = "aab1é€😀";
  function value(t, edge = 0.12) {
    const v = (t) => value(t, edge);
    switch (t.k) {
      case "uint": return Cl.uint(number(edge));
      case "int": return Cl.int(signed(edge));
      case "bool": return Cl.bool(chance(0.5));
      case "principal": return Cl.principal(pick(people));
      case "buff": return Cl.buffer(Uint8Array.from({ length: chance(0.3) ? t.n : int(t.n + 1) }, () => (chance(0.3) ? 0 : int(256))));
      case "string-ascii": return Cl.stringAscii(text(t.n, ASCII));
      case "string-utf8": return Cl.stringUtf8(text(t.n, UTF8));
      case "optional": return chance(0.3) ? Cl.none() : Cl.some(v(t.t));
      case "response": return chance(0.6) ? Cl.ok(v(t.a)) : Cl.error(v(t.b));
      case "list": return Cl.list(times(chance(0.15) ? 0 : int(t.n + 1), () => v(t.t)));
      case "tuple": return Cl.tuple(Object.fromEntries(t.fs.map(([n, t]) => [n, v(t)])));
    }
  }
  function literal(t, full) {
    const v = (t) => literal(t, full);
    switch (t.k) {
      case "uint": return `u${number(0.02)}`;
      case "int": return String(signed(0.02));
      case "bool": return pick(["true", "false"]);
      case "principal": return chance(0.4) ? "tx-sender" : `'${pick(people)}`;
      case "buff": return "0x" + times(chance(0.4) ? t.n : int(t.n + 1), () => int(256).toString(16).padStart(2, "0")).join("");
      case "string-ascii": return JSON.stringify(text(t.n, ASCII));
      case "string-utf8": return `u"${text(t.n, UTF8).replace(/[^\x00-\x7f]/gu, (c) => `\\u{${c.codePointAt(0).toString(16)}}`)}"`;
      case "optional": return full || chance(0.7) ? `(some ${v(t.t)})` : "none";
      case "response": return full ? `(if ${chance(0.75)} (ok ${v(t.a)}) (err ${v(t.b)}))` : chance(0.6) ? `(ok ${v(t.a)})` : `(err ${v(t.b)})`;
      case "list": return `(list${times(full ? 1 + int(t.n) : int(t.n + 1), () => " " + v(t.t)).join("")})`;
      case "tuple": return chance(0.8) ? `{ ${t.fs.map(([n, t]) => `${n}: ${v(t)}`).join(", ")} }` : `(tuple ${t.fs.map(([n, t]) => `(${n} ${v(t)})`).join(" ")})`;
    }
  }

  /** A good signature of a hash, or one with a byte changed. */
  function vector() {
    const k = { ...pick(SIGNED) }, part = pick(["hash", "sig", "key"]), i = 2 + 2 * int(k[part].length / 2 - 1);
    if (chance(0.4)) k[part] = k[part].slice(0, i) + int(256).toString(16).padStart(2, "0") + k[part].slice(i + 2);
    return k;
  }

  /** One contract. `others` are those it may call; `last` says that no other contract calls this one. */
  function contract(name, version, others, trait, last) {
    const g = { name, version, vars: [], maps: [], fts: [], nfts: [], consts: [], fns: [], uses: undefined };
    const defs = [];
    let n = 0, budget = 0, helpers = 0;
    const fresh = (p) => `${p}${n++}`;
    const v2 = version >= 2, v3 = version >= 3, v4 = version >= 4;
    /** Only bytes that one item needs to be read back; some are cut short or are something else. */
    const encoded = (c, t, d) => { const e = `(to-consensus-buff? ${expr(c, chance(0.85) ? t : type(1), d, true)})`; return `(default-to 0x09 ${chance(0.9) ? e : `(slice? (unwrap-panic ${e}) u0 ${few()})`})`; };

    /* An expression's surroundings: `locals`; `ret`, what the function returns, unless there is none; `write`, may it change anything;
       `at`: "fn", "init" (while deployed) or "const"; `fn`: notes on the function: `late` if it can't run while a contract is deployed. */
    const inner = (c, name, t) => ({ ...c, locals: [...c.locals, { name, t }] });

    function expr(c, t, d, full = false) {
      budget--;
      if (d <= 0 || budget < 0) return leaf(c, t, full);
      for (let i = 0; i < 12; i++) {
        const e = pick(chance(0.45) ? ANY : FOR[t.k])(c, t, d - 1, full);
        if (e) return e;
      }
      return leaf(c, t, full);
    }
    function leaf(c, t, full) {
      const own = c.locals.filter((l) => fits(l.t, t));
      if (own.length && chance(0.75)) return pick(own).name;
      const stored = c.at === "const" ? [] : g.vars.filter((v) => fits(v.t, t));
      if (stored.length && chance(0.5)) return `(var-get ${pick(stored).name})`;
      const consts = g.consts.filter((v) => fits(v.t, t));
      if (consts.length && chance(0.4)) return pick(consts).name;
      return literal(t, full);
    }
    const uint = (c, d) => expr(c, U, d), bool = (c, d) => expr(c, B, d), few = () => `u${int(9)}`;
    const state = (c) => c.at !== "const";
    /** What a function that ends early returns. */
    const early = (c, d) => c.ret.k === "response" && chance(0.85) ? `(err ${expr(c, c.ret.b, Math.min(d, 1))})` : expr(c, c.ret, Math.min(d, 1));
    /** Any type that a sequence can have, whose items have type `t`; and the type of its items. */
    const item = (s) => (s.k === "list" ? s.t : { k: s.k, n: 1 });
    const seqOf = (t) => (TEXT.includes(t.k) && chance(0.6) ? { k: t.k, n: 1 + int(8) } : list(1 + int(5), t.k === "buff" || t.k.startsWith("string") ? t : t));
    const seq = () => pick([buff(1 + int(8)), ascii(1 + int(8)), utf8(1 + int(5)), list(1 + int(5), type(1)), list(1 + int(5), U)]);
    const call = (f, args) => `(${[f, ...args].join(" ")})`;
    const args = (c, f, d) => f.params.map((p) => (p.t.k === "trait" ? traitArg(c) : expr(c, p.t, d)));
    const traitArg = (c) => { const own = c.locals.filter((l) => l.t.k === "trait"); return own.length && chance(0.7) ? pick(own).name : `.${pick(others.filter((o) => o.implements)).name}`; };

    function helper(c, params, ret, kind = "private") {
      if (++helpers > 8) return;
      const f = { name: fresh("h"), kind, params: params.map((t) => ({ name: fresh("p"), t })), ret, writes: c.write && kind === "private" && chance(0.3), notes: {} };
      const saved = budget;
      budget = 14;
      const b = expr({ locals: f.params, ret, write: f.writes, at: "fn", fn: f.notes }, ret, 3, true);
      budget = saved;
      defs.push(`(define-${kind} (${f.name}${f.params.map((p) => ` (${p.name} ${show(p.t)})`).join("")})\n  ${b})`);
      g.fns.push(f);
      if (f.notes.late) c.fn.late = true;
      return f.name;
    }

    // a call that gives a value of type `t`
    const callable = (c, f) => (c.write || !f.writes) && !(c.at === "init" && f.notes.late);
    function ownCall(c, t, d) {
      if (!state(c)) return;
      const fs = g.fns.filter((f) => fits(f.ret, t) && callable(c, f));
      if (!fs.length) return;
      const f = pick(fs);
      if (f.notes.late) c.fn.late = true;
      return call(f.name, args(c, f, d));
    }
    function otherCall(c, t, d) {
      if (!state(c)) return;
      const fs = others.flatMap((o) => o.fns.filter((f) => f.kind !== "private" && !f.params.some((p) => p.t.k === "trait") && fits(f.ret, t) && callable(c, f)).map((f) => [o, f]));
      if (!fs.length) return;
      const [o, f] = pick(fs);
      if (f.notes.late) c.fn.late = true;
      return call("contract-call?", ["." + o.name, f.name, ...args(c, f, d)]);
    }
    function traitCall(c, t, d) {
      const ts = c.locals.filter((l) => l.t.k === "trait"), fs = trait?.fns.filter((f) => fits(f.ret, t));
      if (!ts.length || !fs.length || !c.write) return;
      const f = pick(fs);
      return call("contract-call?", [pick(ts).name, f.name, ...args(c, f, d)]);
    }

    // expressions of any type
    const ANY = [
      ownCall, ownCall, otherCall, traitCall, traitCall,
      (c, t, d, full) => (chance(0.5) ? `(if ${bool(c, d)} ${expr(c, t, d, full)} ${expr(c, t, d)})` : `(if ${bool(c, d)} ${expr(c, t, d)} ${expr(c, t, d, full)})`),
      (c, t, d, full) => { // let
        const bs = [];
        let k = c;
        for (let i = 1 + int(3); i > 0; i--) {
          const x = fresh("x"), trait = v2 && c.locals.filter((l) => l.t.k === "trait");
          if (trait?.length && chance(0.2)) { const from = pick(trait); bs.push(`(${x} ${from.name})`); k = inner(k, x, from.t); continue; }
          const u = chance(0.3) ? t : type(1);
          bs.push(`(${x} ${expr(k, u, d, true)})`);
          k = inner(k, x, u);
        }
        return `(let (${bs.join(" ")}) ${statements(k, d)}${expr(k, t, d, full)})`;
      },
      (c, t, d, full) => `(begin ${statements(c, d)}${expr(c, t, d, full)})`,
      (c, t, d, full) => { // match
        const x = fresh("m"), y = fresh("m"), one = chance(0.5), u = type(1), w = type(1);
        if (chance(0.5)) return `(match ${expr(c, opt(u), d, true)} ${x} ${expr(inner(c, x, u), t, d, full && one)} ${expr(c, t, d, full && !one)})`;
        const r = chance(0.4) ? OPS : resp(u, w);
        return `(match ${expr(c, r, d, true)} ${x} ${expr(inner(c, x, r.a), t, d, full && one)} ${y} ${expr(inner(c, y, r.b), t, d, full && !one)})`;
      },
      (c, t, d, full) => `(default-to ${expr(c, t, d, full)} ${expr(c, opt(t), d)})`,
      (c, t, d) => c.at === "fn" && chance(0.2) && `(unwrap-panic ${expr(c, chance(0.5) ? opt(t) : resp(t, type(1)), d, true)})`,
      (c, t, d) => c.at === "fn" && chance(0.1) && `(unwrap-err-panic ${expr(c, resp(type(1), t), d, true)})`,
      (c, t, d) => c.ret && chance(0.6) && `(unwrap! ${expr(c, chance(0.6) ? opt(t) : resp(t, type(1)), d, true)} ${early(c, d)})`,
      (c, t, d) => c.ret && chance(0.5) && `(unwrap-err! ${expr(c, resp(type(1), t), d, true)} ${early(c, d)})`,
      (c, t, d) => c.ret?.k === "response" && `(try! ${expr(c, resp(t, c.ret.b), d, true)})`,
      (c, t, d) => c.ret?.k === "optional" && `(try! ${expr(c, opt(t), d, true)})`,
      (c, t, d) => { // get
        const own = c.locals.filter((l) => l.t.k === "tuple").flatMap((l) => l.t.fs.filter(([, u]) => fits(u, t)).map(([n]) => `(get ${n} ${l.name})`));
        if (own.length && chance(0.7)) return pick(own);
        const f = pick(["a", "q"]), rest = [["b", type(0)], ["r", type(0)]].filter(() => chance(0.5));
        return `(get ${f} ${expr(c, tuple([[f, t], ...rest].sort(([a], [b]) => (a < b ? -1 : 1))), d, true)})`;
      },
      (c, t, d, full) => state(c) && t.k !== "response" && `(print ${expr(c, t, d, full)})`,
      (c, t, d) => { // fold
        const s = seq(), f = state(c) && c.at === "fn" && helper(c, [item(s), t], t);
        return f && `(fold ${f} ${expr(c, s, d, true)} ${expr(c, t, d, true)})`;
      },
      (c, t, d) => !v4 && c.write && t.k !== "response" && `(as-contract ${expr(c, t, d, true)})`,
    ];
    const some = (c, t, d, e) => `(default-to ${expr(c, t, d, true)} ${e})`;
    /** An optional sequence like `t`, from one. */
    function piece(c, t, d) {
      const s = expr(c, t, d, true), at = chance(0.7) ? few() : uint(c, d);
      return pick([
        () => { const longer = { ...t, n: t.n + 1 + int(3) }; return `(as-max-len? ${expr(c, longer, d, true)} u${t.n})`; },
        () => v2 && `(slice? ${s} ${chance(0.6) ? "u0" : few()} ${at})`,
        () => v2 && (t.k !== "list" || WORD.includes(t.t.k)) && `(replace-at? ${s} ${at} ${t.k === "list" || chance(0.15) ? expr(c, item(t), d, true) : literal(item(t)).replace(/^0x$/, "0x07").replace(/""$/, '"q"')})`,
      ])();
    }
    const TEXTS = [
      (c, t, d) => t.n > 1 && `(concat ${expr(c, { ...t, n: t.n >> 1 }, d, true)} ${expr(c, { ...t, n: t.n - (t.n >> 1) }, d, true)})`,
      (c, t, d) => { const e = piece(c, t, d); return e && some(c, t, d, e); },
      (c, t, d) => { const f = c.at === "fn" && helper(c, [item(t)], B); return f && `(filter ${f} ${expr(c, t, d, true)})`; },
      (c, t, d) => { const s = seqOf(t); return s.k !== "list" && t.n === 1 && some(c, t, d, `(${v2 ? "element-at?" : "element-at"} ${expr(c, s, d, true)} ${few()})`); },
      (c, t, d, full) => literal(t, full),
    ];
    const numbers = (t) => { // for uint and int
      const one = (c, d) => expr(c, t, d), lit = () => (t.k === "uint" ? `u${1 + int(9)}` : String(pick([-3, -1, 1, 2, 7]))), zero = t.k === "uint" ? "u0" : "0";
      return [
        (c, _, d) => call("+", times(1 + int(3), () => one(c, d))),
        (c, _, d) => { const a = fresh("a"), b = fresh("b"); return t.k === "uint" && chance(0.85) ? `(let ((${a} ${one(c, d)}) (${b} ${one(c, d)})) (if (>= ${a} ${b}) (- ${a} ${b}) ${zero}))` : call("-", times(1 + int(2), () => one(c, d))); },
        (c, _, d) => call("*", [one(c, d), chance(0.8) ? lit() : one(c, d)]),
        (c, _, d) => call(pick(["/", "mod"]), [one(c, d), chance(0.9) ? lit() : one(c, d)]),
        (c, _, d) => call("pow", [chance(0.8) ? lit() : one(c, d), chance(0.9) ? (t.k === "uint" ? few() : String(int(6))) : one(c, d)]),
        (c, _, d) => (v2 ? call(pick(["bit-and", "bit-or", "bit-xor"]), times(2 + int(2), () => one(c, d))) : call("xor", [one(c, d), one(c, d)])),
        (c, _, d) => v2 && pick([() => call("bit-not", [one(c, d)]), () => call(pick(["bit-shift-left", "bit-shift-right"]), [one(c, d), chance(0.8) ? few() : uint(c, d)])])(),
        (c, _, d) => { const a = fresh("a"); return `(let ((${a} ${one(c, d)})) (if (> ${a} ${zero}) (${pick(["sqrti", "log2"])} ${a}) ${zero}))`; },
        (c, _, d) => state(c) && `(fold ${pick(["+", "+", "*", v2 ? "bit-xor" : "xor"])} ${expr(c, list(4, t), d, true)} ${one(c, d)})`,
        (c, _, d) => v2 && call(`buff-to-${t.k}-${pick(["be", "le"])}`, [expr(c, buff(16), d)]),
        (c, _, d) => v2 && some(c, t, d, call(`string-to-${t.k}?`, [expr(c, chance(0.5) ? ascii(5) : utf8(5), d)])),
      ];
    };
    const FOR = {
      uint: [
        ...numbers(U),
        (c, _, d) => { const a = fresh("a"); return `(let ((${a} ${expr(c, I, d)})) (if (>= ${a} 0) (to-uint ${a}) u0))`; },
        (c, _, d) => `(len ${expr(c, seq(), d, true)})`,
        (c, _, d) => state(c) && g.fts.length > 0 && pick([`(ft-get-supply ${pick(g.fts).name})`, `(ft-get-balance ${pick(g.fts).name} ${expr(c, P, d)})`]),
        (c, _, d) => state(c) && `(stx-get-balance ${expr(c, P, d)})`,
        (c, _, d) => state(c) && v2 && `(get ${pick(["unlocked", "locked", "unlock-height"])} (stx-account ${expr(c, P, d)}))`,
        (c) => state(c) && chance(0.3) && "stx-liquid-supply",
        (c) => state(c) && pick([v4 && "stacks-block-time", v3 ? "stacks-block-height" : "block-height", v3 && "tenure-height", "burn-block-height"]),
      ],
      int: [...numbers(I), (c, _, d) => `(to-int ${chance(0.8) ? call("mod", [uint(c, d), "u99"]) : uint(c, d)})`],
      bool: [
        (c, _, d) => call(pick(["and", "or"]), times(1 + int(3), () => bool(c, d))),
        (c, _, d) => `(not ${bool(c, d)})`,
        (c, _, d) => { const t = type(2); return call("is-eq", times(chance(0.8) ? 2 : 1 + int(3), () => expr(c, t, d))); },
        (c, _, d) => { const t = pick(v2 ? [U, U, I, ascii(4), utf8(3), buff(3)] : [U, I]); return call(pick(["<", "<=", ">", ">="]), [expr(c, t, d), expr(c, t, d)]); },
        (c, _, d) => call(pick(["is-some", "is-none"]), [expr(c, opt(type(1)), d, true)]),
        (c, _, d) => call(pick(["is-ok", "is-err"]), [expr(c, chance(0.5) ? OPS : resp(type(1), type(1)), d, true)]),
        (c, _, d) => c.write && change(c, d), (c, _, d) => c.write && change(c, d),
        (c, _, d) => state(c) && v2 && `(is-standard ${expr(c, P, d)})`,
        () => chance(0.3) && ((k) => `(secp256k1-verify ${k.hash} ${k.sig} ${k.key})`)(vector()),
        (c, _, d) => c.at === "fn" && chance(0.3) && ((k) => `(secp256k1-verify ${chance(0.5) ? `(sha256 ${expr(c, U, d)})` : k.hash} ${k.sig} ${k.key})`)(vector()),
        (c, _, d) => state(c) && v2 && pick(["is-in-mainnet", "is-in-regtest"]),
      ],
      principal: [
        (c) => pick(["tx-sender", state(c) && "contract-caller", v4 && "current-contract", `.${name}`]),
        (c) => { const ts = c.locals.filter((l) => l.t.k === "trait"); return ts.length > 0 && `(contract-of ${pick(ts).name})`; },
        () => v2 && chance(0.4) && `(unwrap-panic (principal-construct? 0x1a ${literal(buff(20)).padEnd(42, "7")}${chance(0.5) ? ` "a-name"` : ""}))`,
      ],
      buff: [...TEXTS,
        (c, t, d) => { const h = [["hash160", 20], ["sha256", 32], ["sha512", 64], ["sha512/256", 32], ["keccak256", 32]].filter(([, n]) => n <= t.n); return h.length > 0 && call(pick(h)[0], [expr(c, pick([U, I, buff(16)]), d)]); },
        (c, t, d) => v4 && t.n >= 32 && c.at === "fn" && ((c.fn.late = true), `(match (contract-hash? ${expr(c, P, d)}) ${((x) => `${x} ${x}`)(fresh("m"))} ${fresh("m")} 0x00)`),
        (c, t) => t.n >= 33 && ((k) => `(match (secp256k1-recover? ${k.hash} ${k.sig}) ${((x) => `${x} ${x}`)(fresh("m"))} ${fresh("m")} 0x01)`)(vector()),
        (c, t, d) => v2 && t.n >= 20 && ((x, y) => `(match (principal-destruct? ${expr(c, P, d)}) ${x} (get hash-bytes ${x}) ${y} (get version ${y}))`)(fresh("m"), fresh("m")),
        (c, t, d) => v2 && t.n >= 32 && `(sha256 (unwrap-panic (to-consensus-buff? ${expr(c, type(2), d, true)})))`,
      ],
      "string-ascii": [...TEXTS, (c, t, d) => v2 && (t.n >= 40 ? call("int-to-ascii", [expr(c, pick([U, I]), d)]) : some(c, t, d, `(as-max-len? (int-to-ascii ${expr(c, pick([U, I]), d)}) u${t.n})`))],
      "string-utf8": [...TEXTS, (c, t, d) => v2 && some(c, t, d, `(as-max-len? (int-to-utf8 ${expr(c, pick([U, I]), d)}) u${t.n})`)],
      optional: [
        (c, t, d, full) => `(some ${expr(c, t.t, d, full)})`,
        (c, t, d, full) => !full && "none",
        (c, t, d) => { const ms = state(c) ? g.maps.filter((m) => fits(m.v, t.t)) : []; return ms.length > 0 && ((m) => `(map-get? ${m.name} ${key(c, m, d)})`)(pick(ms)); },
        (c, t, d) => { const s = seqOf(t.t); return (s.k === "list" || t.t.n >= 1) && `(${v2 ? "element-at?" : "element-at"} ${expr(c, s, d, true)} ${chance(0.8) ? few() : uint(c, d)})`; },
        (c, t, d) => { if (t.t.k !== "uint") return; const s = seq(); return `(${v2 ? "index-of?" : "index-of"} ${expr(c, s, d, true)} ${s.k === "list" ? expr(c, s.t, d) : literal(item(s)).replace(/^0x$/, "0x07").replace(/""$/, '"q"')})`; },
        (c, t, d) => v2 && ["uint", "int"].includes(t.t.k) && call(`string-to-${t.t.k}?`, [expr(c, chance(0.5) ? ascii(5) : utf8(5), d)]),
        (c, t, d) => (t.t.k === "list" || TEXT.includes(t.t.k)) && piece(c, t.t, d),
        (c, t, d) => t.t.k === "principal" && state(c) && g.nfts.length > 0 && ((k) => `(nft-get-owner? ${k.name} ${key(c, k, d)})`)(pick(g.nfts)),
        (c, t, d) => v2 && `(from-consensus-buff? ${show(t.t)} ${encoded(c, t.t, d)})`,
        (c, t, d) => t.t.k === "string-ascii" && v2 && state(c) && `(match (principal-destruct? ${expr(c, P, d)}) ${((x, y) => `${x} (as-max-len? (default-to "none" (get name ${x})) u${t.t.n}) ${y} none`)(fresh("m"), fresh("m"))})`,
        (c, t, d) => `(get w ${expr(c, opt(tuple([["v", type(0)], ["w", t.t]])), d, true)})`,
      ],
      response: [
        (c, t, d) => v4 && t.a.k === "string-ascii" && t.b.k === "uint" && ((u) => u && `(to-ascii? ${expr(c, u, d, true)})`)(pick([[U, 40], [I, 41], [B, 5], [P, 151], [buff(1), 4], [utf8(1), 1], [utf8(5), 5]].filter(([, n]) => n <= t.a.n).map(([u]) => u))),
        (c, t, d) => v4 && state(c) && fits(resp(buff(32), U), t) && c.at === "fn" && ((c.fn.late = true), `(contract-hash? ${expr(c, P, d)})`),
        (c, t) => fits(resp(buff(33), U), t) && ((k) => `(secp256k1-recover? ${k.hash} ${k.sig})`)(vector()),
        (c, t, d, full) => !full && `(ok ${expr(c, t.a, d)})`,
        (c, t, d, full) => !full && chance(0.4) && `(err ${expr(c, t.b, d)})`,
        (c, t, d) => `(if ${chance(0.5) ? "true" : bool(c, d)} (ok ${expr(c, t.a, d, true)}) (err ${expr(c, t.b, d, true)}))`,
        otherCall, otherCall, traitCall,
        (c, t, d) => c.write && fits(OPS, t) && assets(c, d), (c, t, d) => c.write && fits(OPS, t) && assets(c, d),
        (c, t, d) => v4 && c.write && t.b.k === "uint" && limited(c, t.a, d), (c, t, d) => v4 && c.write && t.b.k === "uint" && limited(c, t.a, d),
      ],
      tuple: [
        (c, t, d, full) => `{ ${t.fs.map(([n, t]) => `${n}: ${expr(c, t, d, full)}`).join(", ")} }`,
        (c, t, d, full) => `(tuple ${t.fs.map(([n, t]) => `(${n} ${expr(c, t, d, full)})`).join(" ")})`,
        (c, t, d) => { const some = t.fs.filter(() => chance(0.5)); return some.length > 0 && `(merge ${expr(c, t, d, true)} ${expr(c, tuple(some), d, true)})`; },
      ],
      list: [
        (c, t, d, full) => call("list", times(full ? 1 + int(t.n) : int(t.n + 1), (i) => expr(c, t.t, d, full && i === 0))),
        (c, t, d) => t.n > 1 && `(append ${expr(c, { ...t, n: t.n - 1 }, d, true)} ${expr(c, t.t, d, true)})`,
        ...TEXTS.slice(0, 3),
        (c, t, d) => { // map
          if (c.at !== "fn") return;
          const ss = times(chance(0.7) ? 1 : 2 + int(2), () => { const s = seq(); return { ...s, n: Math.min(s.n, t.n) }; });
          const f = ss.length === 1 && t.t.k === "bool" && chance(0.3) ? (ss[0] = list(t.n, B), "not") : ss.length > 1 && t.t.k === "uint" && chance(0.4) ? (ss.fill(list(t.n, U)), pick(["+", "*"])) : helper(c, ss.map(item), t.t);
          if (!f) return;
          if (ss.length > 1) c.fn.late = true;
          return call("map", [f, ...ss.map((s) => expr(c, s, d, true))]);
        },
      ],
      trait: [],
    };
    const key = (c, m, d) => (chance(0.8) ? pick(m.keys).src : expr(c, m.k, d));
    // inside a limit, amounts are often just what it allows, or one more or less
    const amount = (c, d) => (c.limit && chance(0.6) ? `u${c.limit + pick([0, 0, 1, -1])}` : chance(0.8) ? `u${int(30)}` : uint(c, d));
    const who = (c, d) => (chance(0.6) ? "tx-sender" : expr(c, P, d));

    /** Something that changes the contract's storage, and gives a bool. */
    function change(c, d) {
      const v = g.vars.length > 0 && pick(g.vars), m = g.maps.length > 0 && pick(g.maps);
      return pick([
        () => v && `(var-set ${v.name} ${expr(c, v.t, d)})`,
        () => m && `(${pick(["map-set", "map-set", "map-insert"])} ${m.name} ${key(c, m, d)} ${expr(c, m.v, d)})`,
        () => m && `(map-delete ${m.name} ${key(c, m, d)})`,
      ])();
    }
    /** Something that moves STX or tokens. */
    function assets(c, d) {
      const f = g.fts.length > 0 && pick(g.fts), k = g.nfts.length > 0 && pick(g.nfts);
      return pick([
        () => `(stx-transfer? ${amount(c, d)} ${who(c, d)} ${expr(c, P, d)})`,
        () => v2 && `(stx-transfer-memo? ${amount(c, d)} ${who(c, d)} ${expr(c, P, d)} ${expr(c, buff(16), d)})`,
        () => `(stx-burn? ${amount(c, d)} ${who(c, d)})`,
        () => f && `(ft-mint? ${f.name} ${amount(c, d)} ${expr(c, P, d)})`,
        () => f && `(ft-transfer? ${f.name} ${amount(c, d)} ${who(c, d)} ${expr(c, P, d)})`,
        () => f && `(ft-burn? ${f.name} ${amount(c, d)} ${who(c, d)})`,
        () => k && `(nft-mint? ${k.name} ${key(c, k, d)} ${expr(c, P, d)})`,
        () => k && `(nft-transfer? ${k.name} ${key(c, k, d)} ${who(c, d)} ${expr(c, P, d)})`,
        () => k && `(nft-burn? ${k.name} ${key(c, k, d)} ${who(c, d)})`,
      ])();
    }
    /** A body that may only move what its allowances permit. */
    function limited(c, t, d) {
      if (t.k === "response") return; // the checker wants it looked at
      const inside = { ...c, limit: 1 + int(9) }, most = () => (chance(0.7) ? `u${inside.limit}` : amount(c, 0));
      const from = (kind) => pick([g, ...others].filter((o) => o[kind].length > 0));
      const allowance = () => pick([
        () => `(with-stx ${most()})`, () => `(with-stx ${most()})`,
        () => g.fts.length > 0 && ((o) => `(with-ft ${o === g && chance(0.5) ? "current-contract" : "." + o.name} "${chance(0.2) ? "*" : pick(o.fts).name}" ${most()})`)(from("fts")),
        () => g.nfts.length > 0 && ((o) => { const k = pick(o.nfts); return `(with-nft .${o.name} "${chance(0.2) ? "*" : k.name}" (list ${times(1 + int(3), () => pick(k.keys).src).join(" ")}))`; })(from("nfts")),
        () => chance(0.3) && (version <= 5 ? "(with-stacking u5)" : pick(["(with-staking u5)", "(with-pox)"])),
      ])();
      const as = chance(0.5), allows = as && chance(0.2) ? ["(with-all-assets-unsafe)"] : times(int(4), allowance).filter(Boolean);
      const first = chance(0.8) && assets(inside, 0);
      return `(${as ? "as-contract?" : `restrict-assets? ${who(c, 0)}`} (${allows.join(" ")}) ${first ? `(is-ok ${first}) ` : ""}${statements(inside, d, 0.6)}${expr(inside, t, d, true)})`;
    }
    /** Up to two expressions whose value is dropped. A response can't be. */
    function statements(c, d, p = 0.45) {
      return times(2, () => {
        if (!chance(p)) return "";
        const s = pick([
          () => c.write && change(c, d), () => c.write && change(c, d),
          () => c.write && c.ret?.k === "response" && c.ret.b.k === "uint" && ((a) => a && `(try! ${a})`)(assets(c, d)),
          () => c.write && ((a) => a && `(is-ok ${a})`)(assets(c, d)),
          () => state(c) && `(print ${expr(c, loose(1), d, true)})`,
          () => c.ret && `(asserts! ${chance(0.8) ? `(or ${bool(c, d)} true)` : bool(c, d)} ${early(c, d)})`,
        ])();
        return s ? s + " " : "";
      }).join("");
    }

    function define(kind, params, ret, name = fresh("f")) {
      const f = { name, kind, params, ret, writes: kind !== "read-only" && (kind === "public" || chance(0.6)), notes: {} };
      const c = { locals: params, ret, write: f.writes, at: "fn", fn: f.notes };
      budget = 45;
      // a public function that fails is undone, so most of the time it ends well
      const b = kind === "public" && chance(0.85) ? `(begin ${statements(c, 3, 0.8)}${statements(c, 3)}(if ${chance(0.7) ? "true" : bool(c, 2)} (ok ${expr(c, ret.a, 3, true)}) ${expr(c, ret, 2)}))` : expr(c, ret, 4, true);
      defs.push(`(define-${kind} (${f.name}${params.map((p) => ` (${p.name} ${show(p.t)})`).join("")})\n  ${b})`);
      g.fns.push(f);
    }
    const params = (n) => times(n, () => ({ name: fresh("p"), t: type(2) }));

    const deployed = { locals: [], write: false, at: "init", fn: {} }, constant = { locals: [], write: false, at: "const", fn: {} };
    if (trait?.home === name) defs.push(`(define-trait ${trait.name} (${trait.fns.map((f) => `(${f.name} (${f.params.map((p) => show(p.t)).join(" ")}) ${show(f.ret)})`).join(" ")}))`);
    else if (trait) defs.push(`(use-trait ${(g.uses = fresh("trait-"))} .${trait.home}.${trait.name})`);
    times(int(3), () => { const t = type(2), c = fresh("C"); budget = 10; defs.push(`(define-constant ${c} ${expr(constant, t, 2, true)})`); g.consts.push({ name: c, t }); });
    times(1 + int(3), () => { const t = type(2), v = fresh("v"); budget = 8; defs.push(`(define-data-var ${v} ${show(t)} ${expr(deployed, t, 2)})`); g.vars.push({ name: v, t }); });
    const keys = (k) => times(3, () => { const v = value(k, 0.05); return { v, src: source(v) }; });
    times(int(3), () => { const k = type(1), v = type(2), m = fresh("m"); defs.push(`(define-map ${m} ${show(k)} ${show(v)})`); g.maps.push({ name: m, k, v, keys: keys(k) }); });
    times(int(3), () => { const t = fresh("ft"), cap = chance(0.3) ? ` u${50 + int(500)}` : ""; defs.push(`(define-fungible-token ${t}${cap})`); g.fts.push({ name: t }); });
    times(int(3), () => {
      const k = type(1), t = fresh("nft"), owner = `own-${t}`;
      defs.push(`(define-non-fungible-token ${t} ${show(k)})`, `(define-read-only (${owner} (id ${show(k)})) (nft-get-owner? ${t} id))`);
      g.nfts.push({ name: t, k, keys: keys(k), owner });
    });
    if (trait && (!last || chance(0.5))) {
      for (const f of trait.fns) define(f.kind, f.params.map((p) => ({ name: fresh("p"), t: p.t })), f.ret, f.name);
      if (trait.home !== name && chance(0.5)) defs.push(`(impl-trait .${trait.home}.${trait.name})`);
      g.implements = true;
    }
    const kinds = ["private", "read-only", ...times(3 + int(3), () => pick(["private", "read-only", "public", "public", "public"])), "public"];
    for (const kind of kinds) {
      const ps = params(int(4));
      if (last && g.uses && kind !== "read-only" && chance(0.7) && others.some((o) => o.implements)) ps.push({ name: fresh("t"), t: { k: "trait", name: g.uses } });
      define(kind, ps, kind === "public" ? resp(chance(0.5) ? type(2) : B, chance(0.85) ? U : type(1)) : type(2));
    }
    // while it is deployed: hand out tokens, and run something
    const holders = [`tx-sender`, `.${name}`, ...people.slice(0, 3).map((p) => `'${p}`)];
    for (const f of g.fts) for (const h of holders) if (chance(0.7)) defs.push(`(ft-mint? ${f.name} u${5 + int(30)} ${h})`);
    for (const k of g.nfts) for (const { src } of k.keys) if (chance(0.7)) defs.push(`(nft-mint? ${k.name} ${src} ${pick(holders)})`);
    times(int(3), () => { budget = 12; const e = expr({ ...deployed, write: true }, pick([B, U]), 3, true); defs.push(e.startsWith("(") ? e : `(print ${e})`); });
    if (chance(0.5)) for (let i = defs.length - 1; i > 0; i--) { const j = int(i + 1); [defs[i], defs[j]] = [defs[j], defs[i]]; } // the VM sorts them
    g.source = defs.join("\n") + "\n";
    return g;
  }
  /** A value as source. */
  function source(v) {
    const text = Cl.prettyPrint(v);
    return text.replace(/u"(?:[^"\\]|\\.)*"/g, (s) => s.replace(/[^\x00-\x7f]/gu, (c) => `\\u{${c.codePointAt(0).toString(16)}}`));
  }
  function trait(home) {
    const fns = times(1 + int(2), (i) => {
      const kind = chance(0.8) ? "public" : "read-only";
      return { name: `do-${i}`, kind, params: times(int(3), () => ({ t: type(1) })), ret: resp(chance(0.5) ? B : type(1), U) };
    });
    return { name: "tr", home, fns };
  }
  return { contract, trait, value, type };
}
