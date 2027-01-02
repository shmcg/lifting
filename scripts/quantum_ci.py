"""Build the standalone quantum proof archive sequentially.

Lake's parallel builds on hosted runners twice lost the runner. This driver
uses the pinned Lake environment and Lean directly, limiting compilation to
the archive's modules and fetching only its Mathlib dependency closure.
"""
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1] / "QuantumLifting"
OUT = ROOT / ".lake" / "build" / "lib" / "lean"
IMPORT = re.compile(r"^(?:(?:public|meta|private) )*import (?:all )?([\w.]+)\s*$", re.M)

modules = {
    ".".join(p.relative_to(ROOT).with_suffix("").parts): p
    for prefix in ("Lifting", "Quantum")
    for p in (ROOT / prefix).rglob("*.lean")
}
def imports(path):
    lines = path.read_text(encoding="utf-8").splitlines()
    result = set()
    for line in lines:
        if re.match(r"^(?:(?:public|meta|private) )*import\b", line):
            match = IMPORT.fullmatch(line)
            if not match:
                raise RuntimeError(f"Unsupported import syntax in {path}: {line}")
            result.add(match.group(1))
    return result


deps = {m: imports(p) for m, p in modules.items()}


def run(*args):
    subprocess.run(args, cwd=ROOT, check=True)


def order():
    remaining = set(modules)
    while remaining:
        ready = sorted(m for m in remaining if not deps[m] & remaining)
        if not ready:
            raise RuntimeError("Cyclic local imports: " + ", ".join(sorted(remaining)))
        for m in ready:
            yield m
            remaining.remove(m)


def main():
    external = set().union(*deps.values())
    missing = {m for m in external
               if m.split(".")[0] in {"Lifting", "Quantum"} and m not in modules}
    if missing:
        raise RuntimeError("Missing local modules: " + ", ".join(sorted(missing)))
    unknown = {m for m in external - set(modules)
               if m.split(".")[0] not in {"Mathlib", "Lean", "Init", "Std"}}
    if unknown:
        raise RuntimeError("Unsupported external imports: " + ", ".join(sorted(unknown)))
    mathlib = sorted(m for m in external if m == "Mathlib" or m.startswith("Mathlib."))
    if sys.argv[1:] == ["cache"]:
        if not mathlib:
            raise RuntimeError("No Mathlib imports found")
        run("lake", "exe", "cache", "get", *mathlib)
    elif sys.argv[1:] == ["build"]:
        for i, m in enumerate(order(), 1):
            target = OUT.joinpath(*m.split(".")).with_suffix(".olean")
            target.parent.mkdir(parents=True, exist_ok=True)
            print(f"[{i}/{len(modules)}] {m}", flush=True)
            run("lake", "env", "lean", "-j", "1", "-DautoImplicit=false",
                "-DwarningAsError=true", "-o", str(target), str(modules[m]))
    else:
        raise SystemExit("usage: quantum_ci.py cache|build")


if __name__ == "__main__":
    main()
