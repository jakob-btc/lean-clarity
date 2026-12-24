#!/usr/bin/env python3
"""Download the contract sources that aren't in this repository, and check every source against its SHA-256 in manifest.json.

The sBTC contracts belong to the sBTC project, so they are downloaded from mainnet and not kept here.
`--check` checks the files on disk only. `--record` downloads every contract again and writes a new manifest.
"""
import hashlib, json, pathlib, sys, time, urllib.request

ROOT = pathlib.Path(__file__).resolve().parent.parent / "contracts" / "mainnet"
MANIFEST = ROOT / "manifest.json"
API = "https://api.hiro.so"


def get(path):
    req = urllib.request.Request(API + path, headers={"User-Agent": "contract-source-fetch"})
    for wait in (2, 5, 10, None):
        try:
            with urllib.request.urlopen(req, timeout=30) as r:
                return json.load(r)
        except OSError as e:
            if wait is None:
                sys.exit(f"cannot download {API + path}: {e}")
            time.sleep(wait)


def source(contract):
    return get(f"/v2/contracts/source/{contract.replace('.', '/')}?proof=0")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def record(entries):
    for e in entries:
        src, meta = source(e["contract"]), get(f"/extended/v1/contract/{e['contract']}")
        data = src["source"].encode()
        (ROOT / e["file"]).write_bytes(data)
        e.update(sha256=sha(data), clarity_version=meta.get("clarity_version"), publish_height=src["publish_height"], tx_id=meta.get("tx_id"))
    MANIFEST.write_text(json.dumps(entries, indent=2) + "\n")


def main():
    entries = json.loads(MANIFEST.read_text())
    if "--record" in sys.argv:
        record(entries)
    bad = []
    for e in entries:
        path = ROOT / e["file"]
        if path.exists():
            ok = sha(path.read_bytes()) == e["sha256"]
        elif "--check" in sys.argv:
            ok = False
        else:
            data = source(e["contract"])["source"].encode()
            ok = sha(data) == e["sha256"]
            if ok:
                path.write_bytes(data)
                print("downloaded " + e["contract"])
        if not ok:
            bad.append(e["contract"])
    if bad:
        sys.exit("missing, or not the recorded source: " + ", ".join(bad))
    print(f"all {len(entries)} sources match the recorded hashes")


main()
