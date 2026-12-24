// Real contracts from mainnet. Their sources belong to others, so the repository only has a list of them, with their hashes.
// usage, on the host, since these need the network: node harness/corpus.mjs sample <seed>   chooses contracts, and writes the list
//                                                    node harness/corpus.mjs fetch           downloads those on the list
//                                                    node harness/corpus.mjs more <trees>    adds what those need and the list lacks
// scripts/corpus.sh does the rest, offline, and harness/real.mjs the calls.
import crypto from "crypto";
import fs from "fs";

export const LIST = "harness/corpus.json";
const DIR = "harness/corpus";
const [command, arg, other] = process.argv.slice(2);
const API = "https://api.hiro.so";
const sleep = (ms) => new Promise((done) => setTimeout(done, ms));
const hash = (src) => crypto.createHash("sha256").update(src).digest("hex");
export const file = (id) => `${DIR}/${id}.clar`;

async function get(path) {
  for (let i = 0; ; i++) {
    await sleep(1250 * 3 ** i); // under 50 requests a minute
    const r = await fetch(API + path, { headers: { "User-Agent": "contract-source-fetch" } }).catch((e) => ({ status: String(e) }));
    if (r.ok) return r.json();
    if (r.status === 404 || i === 3) { console.log(`${path}: ${r.status}`); return undefined; }
  }
}

export const bare = (src) => src.replace(/;;.*/g, "");
/** The first epoch of each Clarity version. */
export const FIRST = { 2: "2.1", 3: "3.0", 4: "3.3", 5: "3.4", 6: "4.0", 7: "4.1" };
/** The contracts that a source names, other than those the network came with. */
export function named(id, src) {
  const [deployer] = id.split("."), found = new Set();
  for (const m of bare(src).matchAll(/'(S[0-9A-Z]{28,41}\.[a-zA-Z][\w-]*)|(?<![\w'")])\.([a-zA-Z][\w-]*)/g)) found.add(m[1] ?? `${deployer}.${m[2]}`);
  return [...found].filter((x) => x !== id && !/^S[PT]0{10}/.test(x));
}

async function sample(seed) {
  let state = Number(seed) >>> 0;
  const rand = (n) => { state = (Math.imul(state, 1664525) + 1013904223) >>> 0; return Math.floor((state / 2 ** 32) * n); };
  const { epochs } = await get("/v2/pox"), heights = [];
  const chosen = new Map(), shapes = new Set(), deployers = {}, sources = new Map();
  async function read(id) {
    if (sources.has(id)) return sources.get(id);
    const c = await get(`/extended/v1/contract/${id}`);
    sources.set(id, c?.source_code ? c : undefined);
    return sources.get(id);
  }
  // many contracts are copies that differ in names, numbers and texts only
  const shape = (src) => hash(bare(src).replace(/"[^"]*"/g, "").replace(/'S\w+/g, "").replace(/\d+/g, "").replace(/\s+/g, " "));
  function add(id, c, group) {
    if (chosen.has(id) || !/^S[PM]/.test(id)) return;
    const s = shape(c.source_code), d = id.split(".")[0];
    if (group !== "needed") {
      if (shapes.has(s) || (deployers[d] ?? 0) >= 3) return;
      deployers[d] = (deployers[d] ?? 0) + 1;
    }
    shapes.add(s);
    chosen.set(id, { group, ...c });
  }
  const first = await get("/extended/v1/tx?type=smart_contract&limit=1");
  while ([...chosen.values()].length < 250) {
    const page = await get(`/extended/v1/tx?type=smart_contract&limit=50&offset=${rand(first.total)}`);
    let left = 8;
    for (const t of page?.results ?? []) {
      heights.push([t.block_height, t.burn_block_height]);
      if (t.tx_status !== "success" || left === 0 || chosen.has(t.smart_contract.contract_id)) continue;
      const before = chosen.size;
      add(t.smart_contract.contract_id, { source_code: t.smart_contract.source_code, clarity_version: t.smart_contract.clarity_version, block_height: t.block_height }, "deployed");
      left -= chosen.size - before;
    }
    console.log(`deployed: ${chosen.size}`);
  }
  for (let i = 0; i < 160; i++) {
    const h = i % 3 ? 200000 + rand(first.results[0].block_height - 200000) : 20000 + rand(150000);
    for (const t of (await get(`/extended/v2/blocks/${h}/transactions?limit=50`))?.results ?? []) {
      heights.push([t.block_height, t.burn_block_height]);
      const id = t.contract_call?.contract_id;
      if (!id || /^SP0{10}/.test(id) || chosen.has(id)) continue;
      const c = await read(id);
      if (c) add(id, c, "called");
    }
    console.log(`with called: ${chosen.size}`);
  }
  const queue = [...chosen].flatMap(([id, c]) => named(id, c.source_code));
  while (queue.length) {
    const id = queue.pop();
    if (chosen.has(id) || (sources.has(id) && !sources.get(id))) continue;
    const c = await read(id);
    if (!c) continue;
    add(id, c, "needed");
    queue.push(...named(id, c.source_code));
    console.log(`with needed: ${chosen.size}, ${queue.length} to look at`);
  }
  heights.sort((a, b) => a[0] - b[0]);
  const epochOf = (height) => {
    const burn = (heights.findLast(([h]) => h <= height) ?? heights[0])[1];
    const e = epochs.find((e) => e.start_height <= burn && burn < e.end_height).epoch_id;
    return e === "Epoch2_05" ? "2.05" : `${e[5]}.${e[6]}`;
  };
  fs.mkdirSync(DIR, { recursive: true });
  const list = [];
  for (const [id, c] of [...chosen].sort(([, a], [, b]) => a.block_height - b.block_height)) {
    fs.writeFileSync(file(id), c.source_code);
    // a deployment that names no version doesn't show it in the list of transactions
    const version = c.clarity_version ?? (await get(`/extended/v1/contract/${id}`))?.clarity_version ?? null;
    list.push({ id, group: c.group, version, epoch: epochOf(c.block_height), height: c.block_height, sha256: hash(c.source_code) });
  }
  write(list);
}
function write(list) {
  fs.writeFileSync(LIST, "[\n" + list.map((c) => "  " + JSON.stringify(c)).join(",\n") + "\n]\n");
  console.log(`${list.length} contracts`);
}

async function fetchAll() {
  fs.mkdirSync(DIR, { recursive: true });
  for (const c of JSON.parse(fs.readFileSync(LIST, "utf8"))) {
    if (fs.existsSync(file(c.id)) && hash(fs.readFileSync(file(c.id))) === c.sha256) continue;
    const src = (await get(`/extended/v1/contract/${c.id}`))?.source_code;
    if (src === undefined || hash(src) !== c.sha256) throw new Error(`${c.id}: not the listed source`);
    fs.writeFileSync(file(c.id), src);
  }
}

/** Add what the simulator missed when it deployed those on the list. */
async function more(trace) {
  const list = JSON.parse(fs.readFileSync(LIST, "utf8")), missing = new Set();
  const lacks = (id) => id && !list.some((c) => c.id === id);
  for (const { id: me, vm } of JSON.parse(fs.readFileSync(trace, "utf8")).contracts) {
    if (!vm) continue;
    const id = vm.match(/unresolved contract '([^']+)'/)?.[1];
    if (lacks(id)) missing.add(id);
    const src = bare(fs.readFileSync(file(me), "utf8")); // it stops at the first, but needs every trait
    for (const m of src.matchAll(/\((?:use-trait\s+\S+|impl-trait)\s+(?:'(S[0-9A-Z]+))?\.([\w-]+)\./g)) { const t = `${m[1] ?? me.split(".")[0]}.${m[2]}`; if (lacks(t)) missing.add(t); }
  }
  for (const id of missing) {
    const c = await get(`/extended/v1/contract/${id}`);
    if (!c?.source_code) continue;
    fs.writeFileSync(file(id), c.source_code);
    const epoch = (list.findLast((x) => x.height <= c.block_height) ?? list[0]).epoch;
    list.push({ id, group: "needed", version: c.clarity_version ?? 1, epoch, height: c.block_height, sha256: hash(c.source_code) });
    list.sort((a, b) => a.height - b.height);
  }
  write(list);
}

/** Deploy them all on the simulator, oldest first, each in its epoch, and write down the official parser's trees. */
async function trees(out) {
  const { start } = await import("./sim.mjs"), { tree } = await import("./tree.mjs");
  const { sim, log } = await start();
  // the simulator puts the network's own contracts at their testnet address, whatever the source says
  const TEST = String(26n << 160n), MAIN = String(22n << 160n), real = (form) => form.replaceAll(`'${TEST}`, `'${MAIN}`);
  const contracts = [];
  let left = JSON.parse(fs.readFileSync(LIST, "utf8")), before = Infinity;
  // contracts of one block aren't always in order, so go over those that failed until none is left that can be deployed
  while (left.length && left.length < before) {
    before = left.length;
    left = left.filter((c) => {
      const [sender, name] = c.id.split("."), src = fs.readFileSync(file(c.id), "utf8");
      if (hash(src) !== c.sha256) throw new Error(`${c.id}: not the listed source; run corpus.mjs fetch`);
      try {
        const present = sim.getContractSource(c.id);
        if (present !== undefined && present !== src) throw new Error("the simulator comes with another version of it");
        if (present === undefined) {
          sim.setEpoch([c.epoch, FIRST[c.version] ?? "2.0"].sort((a, b) => a - b).at(-1));
          sim.mintSTX(sender, 1000000000000n); // some pay for something as they are deployed
          sim.deployContract(name, src, { clarityVersion: c.version }, sender);
        }
        const { forms, order } = tree(sim.getContractAST(c.id));
        contracts.push({ id: c.id, file: file(c.id), version: c.version, forms: src.includes("ST00000") ? forms : forms.map(real), order });
        return false;
      } catch (e) { c.vm = String(e?.message ?? e).slice(0, 300); return true; }
    });
  }
  const deployed = contracts.length;
  for (const c of left) contracts.push({ id: c.id, file: file(c.id), version: c.version, vm: c.vm });
  fs.writeFileSync(out, JSON.stringify({ mode: "corpus", contracts }));
  log(`${contracts.length} contracts, ${deployed} deployed on the simulator`);
}

/** Adds up what `real.mjs` and `replay` said about the calls, and fails if any result differed. */
function calls(dir) {
  const read = (end) => fs.readdirSync(dir).filter((f) => f.endsWith(end)).map((f) => fs.readFileSync(`${dir}/${f}`, "utf8"));
  const total = { targets: 0, programs: 0, calls: 0, bad: 0, refused: 0 }, ends = {}, why = {};
  const add = (reason, n, first) => { const w = (why[reason] ??= { n: 0, first }); w.n += n; };
  for (const log of read(".log")) {
    const said = JSON.parse(log.trim().split("\n").at(-1));
    total.targets += said.targets;
    for (const [end, n] of Object.entries(said.ends)) ends[end] = (ends[end] ?? 0) + n;
    for (const [reason, ids] of Object.entries(said.skipped)) add(reason.replace(/, such as .*/, ""), ids.length, ids[0]);
  }
  const replays = read(".txt");
  for (const text of replays) {
    const m = text.match(/: (\d+) programs, (\d+) calls, (\d+) programs with a mismatch, (\d+) refused/);
    if (!m) throw new Error(`no result: ${text.slice(0, 300)}`);
    ["programs", "calls", "bad", "refused"].forEach((k, i) => { total[k] += Number(m[i + 1]); });
    for (const [, n, first, reason] of text.matchAll(/^  refused (\d+), such as ([^:]+): (?:line _ \S+ )?(.*)$/gm)) add(`the loader: ${reason.replace(/, \{.*?\} and nothing;/, ";")}`, Number(n), first);
    if (Number(m[3])) console.log(text);
  }
  console.log(`\ncalls: ${total.targets} contracts have functions; ${total.programs - total.refused} were called, ${total.calls} times, and ${total.bad} of them differed`);
  console.log(Object.entries(ends).sort(([, a], [, b]) => b - a).map(([k, n]) => `  ${k} ${n}`).join("\n") + "\nleft out:");
  for (const [reason, { n, first }] of Object.entries(why).sort(([, a], [, b]) => b.n - a.n)) console.log(`${String(n).padStart(5)}  ${reason}   e.g. ${first}`);
  if (total.bad || !total.calls || replays.length !== read(".log").length) process.exit(1);
}

/** Makes Clarinet projects of the contracts, each with what they use as downloads. */
function projects(dir, count) {
  fs.rmSync(dir, { recursive: true, force: true });
  const list = new Map(JSON.parse(fs.readFileSync(LIST, "utf8")).map((c) => [c.id, c])), ids = [...list.keys()].sort();
  const source = (id) => fs.readFileSync(file(id), "utf8");
  for (let i = 0; i < count; i++) {
    const own = ids.filter((_, k) => k % count === i), all = new Set(own), cache = `${dir}/${i}/.cache/requirements`;
    for (const id of all) for (const x of named(id, source(id))) if (list.has(x)) all.add(x);
    fs.mkdirSync(cache, { recursive: true });
    const version = (id) => list.get(id).version ?? 1;
    for (const id of all) {
      fs.writeFileSync(own.includes(id) ? `${dir}/${i}/${id}.clar` : `${cache}/${id}.clar`, source(id));
      if (!own.includes(id)) fs.writeFileSync(`${cache}/${id}.json`, JSON.stringify({ clarity_version: `Clarity${version(id)}` }));
    }
    fs.writeFileSync(`${dir}/${i}/Clarinet.toml`, own.map((id) => `[contracts."${id}"]\npath = "${id}.clar"\nclarity_version = ${version(id)}\n`).join("\n"));
  }
}

/** Does any recorded call contradict what `clarity check` says of its function: that it never succeeds, or whose tokens it can move? */
function answers(dir, real) {
  // the simulator has the contracts at testnet addresses, which differ in the second letter and in the checksum at the end
  const key = (id) => id.replace(/^S.(.{28})[^.]*/, "$1"), said = new Map(), total = { functions: 0, calls: 0, paid: 0, unsure: 0, wrong: 0 };
  for (const d of fs.readdirSync(dir)) for (const c of JSON.parse(fs.readFileSync(`${dir}/${d}/answers.json`, "utf8"))) {
    said.set(key(c.contract), c.functions ?? {});
    total.functions += Object.keys(c.functions ?? {}).length;
  }
  for (const f of fs.readdirSync(real).filter((f) => f.endsWith(".json"))) for (const p of JSON.parse(fs.readFileSync(`${real}/${f}`, "utf8")).programs) {
    for (const s of p.steps) {
      const answer = s.kind === "call" && said.get(key(s.contract))?.[s.fn];
      if (!answer || !s.result.startsWith("(ok")) continue;
      total.calls++;
      const payers = new Set([...s.moved, ...s.nftMoved, ...s.stxMoved].map(([who]) => who).filter((who) => who !== s.sender));
      total.paid += payers.size;
      const listed = (who) => answer.moves.some((m) => m.includes(" of an address from ") ||
        (key(who) === key(s.contract) ? / of the contract(,|$)/.test(m) : who.includes(".") && new RegExp(`[ .]${who.split(".")[1]}(,|$)`).test(m)));
      const missing = [...payers].filter((who) => !listed(who));
      if (missing.length && !answer.complete) total.unsure += missing.length;
      else if (missing.length || answer.neverSucceeds) { total.wrong++; console.log(`wrong: ${s.contract}.${s.fn} ${missing}`); }
    }
  }
  console.log(`\nclarity check: answers for ${total.functions} functions; ${total.calls} of the calls to them succeed. Someone other than the signer pays ${total.paid} times: ${total.unsure} times the answer is that it can't tell, and ${total.wrong} calls contradict it`);
  if (total.wrong || !total.paid) process.exit(1);
}

/** Counts what `replay` printed for the trees. */
function report(printed) {
  const list = new Map(JSON.parse(fs.readFileSync(LIST, "utf8")).map((c) => [c.id, c]));
  const rows = fs.readFileSync(printed, "utf8").split("\n").filter((l) => l.startsWith("{")).map((l) => JSON.parse(l)).map((r) => ({ ...list.get(r.id), ...r }));
  const plain = (e) => e.replace(/^(in its world: )?(?:[^\s:]+: )+(?=\S)/, "$1").replace(/'?S[A-Z0-9]{28,}[\w.-]*/g, "…").replace(/\b[u]?\d+\b/g, "N");
  const table = (title, keys, of = rows) => {
    const seen = new Map();
    for (const r of of) for (const k of keys(r)) seen.set(k, [...(seen.get(k) ?? []), r.id]);
    console.log(`\n${title} (${of.length} contracts)`);
    for (const [k, ids] of [...seen].sort((a, b) => b[1].length - a[1].length).slice(0, 40)) console.log(`${String(ids.length).padStart(5)}  ${k.slice(0, 200)}   e.g. ${ids[0]}`);
  };
  table("Clarity version", (r) => [String(r.version)]);
  table("syntax tree", (r) => [r.tree.replace(/: .*/s, "")]);
  table("loader", (r) => [plain(r.load)]);
}

if (process.argv[1].endsWith("corpus.mjs")) {
if (command === "sample") await sample(arg);
else if (command === "fetch") await fetchAll();
else if (command === "more") await more(arg);
else if (command === "trees") await trees(arg);
else if (command === "report") report(arg);
else if (command === "calls") calls(arg);
else if (command === "projects") projects(arg, Number(other));
else if (command === "answers") answers(arg, other);
else throw new Error("usage: corpus.mjs sample <seed> | fetch | more <trees> | trees <out> | report <printed by replay> | calls <folder> | projects <folder> <count> | answers <projects> <calls>");
}
