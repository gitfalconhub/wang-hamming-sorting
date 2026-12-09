"""Compare the public theorem's count definitions to a pinned upstream Lean source."""
import argparse
import hashlib
from pathlib import Path
import re
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parents[1]
COMMIT = "ffb72abdd731d6916cafe00b496f141cddb50081"
BLOB = "c4fcd8cc742fbf01d0e4f33ac09c68ad03920add"
UPSTREAM = ("https://raw.githubusercontent.com/lefttosolve2/open-math-agents/"
            + COMMIT + "/statements/mo-491521.lean")


def declarations(source):
    # These two declarations have no nested comments and end at a top-level declaration.
    code = re.sub(r"/-.*?-/", "", source, flags=re.S)
    matches = re.finditer(r"^def (jumps|volume)\b.*?(?=^(?:def |theorem |end\b)|\Z)",
                          code, re.M | re.S)
    return {m.group(1): m.group(0).strip() for m in matches}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("source", nargs="?", type=Path,
                        help="Use a local copy of upstream statements/mo-491521.lean")
    parser.add_argument("--fetch", action="store_true", help="Additionally allow a live check against the upstream server")
    args = parser.parse_args()
    if args.fetch:
        with urlopen(UPSTREAM, timeout=30) as response:
            data = response.read()
    else:
        source = args.source or ROOT / "third_party/left-to-solve/mo-491521.source.txt"
        data = source.read_bytes()
    blob = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
    if blob != BLOB:
        raise SystemExit(f"Upstream source differs from pinned Git blob: {blob}")
    reference = declarations(data.decode("utf-8"))
    if set(reference) != {"jumps", "volume"}:
        raise SystemExit("Expected both upstream counting definitions")
    for relative in ("WangEight/Original.lean", "WangSorting/UpstreamAudit.lean"):
        if declarations((ROOT / relative).read_text()) != reference:
            raise SystemExit(f"Counting definitions differ in {relative}")
    print(f"Both complete definitions match the upstream Git blob {BLOB} in both Lean files.")


if __name__ == "__main__":
    main()
