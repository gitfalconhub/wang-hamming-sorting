"""Offline serial replay of the 62-module fixed-weight proof.

Use a matching Lean 4.33.1 executable directory and a prebuilt Mathlib
checkout with its Lake packages. The proof imports no external project oleans.
"""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
PIN = "0df444a360eaa60ab8c11dca51a86af692955474"
SOURCE = HERE / "source"
MODULES = (HERE / "modules.txt").read_text().splitlines()
SAFE = {"propext", "Quot.sound", "Classical.choice"}


def verify_sources():
    paths = set()
    for line in (HERE / "source.sha256").read_text().splitlines():
        digest, name = line.split("  ", 1)
        path = HERE / name
        if sha256(path.read_bytes()).hexdigest() != digest:
            raise ValueError(f"Source hash mismatch in {name}")
        paths.add(path)
    expected = {SOURCE / (m.replace(".", "/") + ".lean") for m in MODULES}
    if len(MODULES) != 62 or expected != paths or set(SOURCE.rglob("*.lean")) != paths:
        raise ValueError("Source inventory does not match the module list")
    if any(SOURCE.rglob("*.olean")):
        raise ValueError("Use a clean source directory without compiled objects")


def check_axioms(text):
    for name in ("Wang.FixedWeight.remark_four",
                 "Wang.StatementAudit.fixed_weight_ordinary",
                 "Wang.StatementAudit.sorted_weight"):
        match = re.search(re.escape("'" + name + "' depends on axioms: [") +
                          r"([^\]]*)\]", text)
        if not match or set(match.group(1).split(", ")) - SAFE:
            raise ValueError(f"Missing or unexpected axiom audit for {name}")


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--bin", type=Path, required=True, help="Lean toolchain bin directory")
    parser.add_argument("--packages", type=Path, required=True,
                        help="Path to .lake/packages containing mathlib and its dependencies")
    parser.add_argument("--all-kernels", action="store_true",
                        help="Additionally run leanchecker on every dependency")
    args = parser.parse_args()
    verify_sources()
    binary = args.bin.resolve()
    packages = args.packages.resolve()
    guard = HERE / "limited_lean.py"
    deps = [packages / name / ".lake/build/lib/lean" for name in
            ("mathlib", "plausible", "LeanSearchClient", "importGraph",
             "proofwidgets", "aesop", "Qq", "batteries", "Cli")]
    head = packages / "mathlib/.git/HEAD"
    if head.is_file():
        revision = head.read_text().strip()
        if revision.startswith("ref: "):
            ref = head.parent / revision[5:]
            revision = ref.read_text().strip() if ref.exists() else ""
        if revision and revision != PIN:
            raise ValueError("Mathlib revision differs from " + PIN)
    if not (deps[0] / "Mathlib.olean").exists():
        raise FileNotFoundError("A prebuilt Mathlib is required")
    env = os.environ.copy()
    for key in ("LEAN_NUM_THREADS", "OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS",
                "MKL_NUM_THREADS", "VECLIB_MAXIMUM_THREADS"):
        env[key] = "1"
    env["PATH"] = str(binary) + os.pathsep + env.get("PATH", "")
    with TemporaryDirectory(prefix="wang-full-replay-") as dest:
        target = Path(dest)
        env["LEAN_PATH"] = os.pathsep.join(map(str, [target, *deps]))

        def run(name, *argv):
            result = subprocess.run([sys.executable, "-B", str(guard), str(binary / name), *argv],
                                    cwd=SOURCE, env=env, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT)
            print(result.stdout, end="", flush=True)
            result.check_returncode()
            if "sorryAx" in result.stdout:
                raise ValueError("Unexpected placeholder axiom")
            return result.stdout

        version = run("lean", "--version")
        if "4.33.1" not in version:
            raise ValueError("Use Lean 4.33.1")
        for mod in MODULES:
            stem = mod.replace(".", "/")
            out = target / (stem + ".olean")
            out.parent.mkdir(exist_ok=True, parents=True)
            print("Compiling", mod, flush=True)
            log = run("lean", "-j1", "-DwarningAsError=true", "-o", str(out), stem + ".lean")
            if mod == "StatementAudit":
                check_axioms(log)
        for mod in (MODULES if args.all_kernels else ["CyclicSign", "FullRemarkFour", "StatementAudit"]):
            print("Replaying", mod, flush=True)
            run("leanchecker", "-v", mod)
        print("All checks passed")


if __name__ == "__main__":
    main()
