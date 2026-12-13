"""Verify sources, build in isolation and audit the three-block comparisons."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

parser = argparse.ArgumentParser()
parser.add_argument("--sources-only", action="store_true")
parser.add_argument("--limiter", type=Path, help="Python wrapper for each Lean invocation")
args = parser.parse_args()
here = Path(__file__).resolve().parent
repo = here.parents[1]
prefix = [] if args.limiter is None else [sys.executable, "-B", str(args.limiter.resolve())]
paths = []
expected = {}
for line in (here / "sources.sha256").read_text().splitlines():
    digest, rel = line.split()
    p = Path(rel)
    if p.is_absolute() or ".." in p.parts or p.suffix != ".lean" or p in expected:
        raise ValueError(f"Invalid source path {p}")
    if p.parent == Path("checks/two-blocks"):
        data = (repo / p).read_bytes()
        p = Path(p.name)
    else:
        data = ((here if len(p.parts) == 1 else repo) / p).read_bytes()
    if p in expected:
        raise ValueError(f"Repeated local module {p}")
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"Changed source {rel}")
    paths.append(p)
    expected[p] = data
print(f"Verified {len(paths)} Lean sources.", flush=True)
if args.sources_only:
    raise SystemExit(0)

with tempfile.TemporaryDirectory(prefix="wang-three-blocks-") as tmp:
    work = Path(tmp)
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    env["LEAN_PATH"] = str(work) + os.pathsep + env["LEAN_PATH"]
    def run(*cmd, capture=False):
        return subprocess.run([*prefix, *cmd], cwd=work, env=env, text=True, check=True,
                              stdout=subprocess.PIPE if capture else None).stdout

    run("lean", "--version")
    names = []
    local = []
    for p in paths:
        print("Compiling", p, flush=True)
        (work / p).parent.mkdir(parents=True, exist_ok=True)
        (work / p).write_bytes(expected[p])
        run("lean", "-j1", "-DwarningAsError=true", "-o", p.with_suffix(".olean"), p)
        if len(p.parts) == 1:
            local.append(p.stem)
            ns = {"PathKernel": "WangSorting.Crossing", "TailKernel": "WangSorting.Crossing", "ReturnWords": "WangSorting.ThreeReturn",
                  "ReturnReview": "ReturnReview", "TailReview": "ReturnReview",
                  "TailWords": "WangSorting.FreeTail"}.get(p.stem, "WangSorting." + p.stem)
            names.extend(ns + "." + t for t in
                         re.findall(r"^theorem ([\w.]+)", expected[p].decode(), re.M))
    for name in local:
        run("leanchecker", "-v", name)
    required = {"WangSorting.ThreeReturn.three_blocks_return",
                "WangSorting.FreeTail.three_blocks_tail",
                "ReturnReview.check_return", "ReturnReview.check_tail"}
    if not required.issubset(names):
        raise ValueError("Missing endpoint theorem")
    src = "import TailReview\n"
    src += "".join("#print " + name + "\n" for name in sorted(required))
    src += "".join("#print axioms " + name + "\n" for name in names)
    (work / "VerifyThreeBlocks.lean").write_text(src)
    report = run("lean", "-j1", "-DwarningAsError=true", "VerifyThreeBlocks.lean", capture=True)
    print(report)
    found = set(re.findall(r"^'([^']+)' does not depend on any axioms$", report, re.M))
    for name, raw in re.findall(r"^'([^']+)' depends on axioms:\s*\[([^\]]*)\]", report, re.M):
        if not set(x.strip() for x in raw.split(",")) <= {"propext","Classical.choice","Quot.sound"}:
            raise ValueError((name, raw))
        found.add(name)
    if found != set(names):
        raise ValueError(found ^ set(names))
    print(f"PASS. {len(paths)} sources compiled, {len(local)} modules replayed, "
          f"{len(found)} public theorems audited.")
