"""Verify the source manifest and rebuild the proof in a fresh directory."""
import argparse
import hashlib
import os
from pathlib import Path
import re
import subprocess
import tempfile

parser = argparse.ArgumentParser()
parser.add_argument("--sources-only", action="store_true")
parser.add_argument("--limiter", type=Path, help="Optional Python wrapper for each command")
args = parser.parse_args()
here = Path(__file__).resolve().parent
repo = here.parents[1]
prefix = [] if args.limiter is None else [os.sys.executable, "-B", str(args.limiter.resolve())]
with tempfile.TemporaryDirectory(prefix="wang-four-") as tmp:
    work = Path(tmp)
    paths = []
    for line in (here/"sources.sha256").read_text().splitlines():
        sha, rel = line.split()
        src = (repo if "/" in rel else here)/rel
        data = src.read_bytes()
        if hashlib.sha256(data).hexdigest() != sha:
            raise ValueError(f"Changed source {rel}")
        (work/rel).parent.mkdir(parents=True, exist_ok=True)
        (work/rel).write_bytes(data)
        paths.append(Path(rel))
    print(f"Verified {len(paths)} source files.", flush=True)
    if args.sources_only:
        raise SystemExit(0)
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    env["LEAN_PATH"] = str(work)+os.pathsep+env["LEAN_PATH"]
    def run(*cmd, capture=False):
        return subprocess.run([*prefix,*cmd], cwd=work, env=env, check=True,
                              text=True, stdout=subprocess.PIPE if capture else None).stdout
    for path in paths:
        print(path, flush=True)
        run("lean","-j1","-DwarningAsError=true","-o",path.with_suffix(".olean"),path)
    run("leanchecker","-v","FixedFour")
    report = run("lean","-j1","-DwarningAsError=true",here/"CheckFixedFour.lean",capture=True)
    print(report)
    for key in ["WangSorting.FixedFour.cutoff_four","WangSorting.FixedFour.increment",
                "WangSorting.FixedFour.lists","FixedFourReview.direct"]:
        pattern = "'"+re.escape(key)+r"' depends on axioms:\s*\[([^\]]*)\]"
        row = re.search(pattern,report)
        if row is None or not set(a.strip() for a in row[1].split(",")) <= {
            "propext","Classical.choice","Quot.sound"
        }:
            raise ValueError(f"Unexpected axioms for {key}")
    print("PASS")
