"""Fetch the Mathlib cache for the imports used by Lifting and its dependencies."""
from pathlib import Path
import re
import subprocess

root = Path(__file__).resolve().parents[1]
packages = root / ".lake" / "packages"
sources = {
    "Lifting": root,
    "CslibFrontier": packages / "cslib-frontier",
    "Cslib": packages / "cslib",
}
# The pinned packages put one import on a line. Missing a cache entry is harmless.
imports = re.compile(r"^(?:(?:public|meta|private) )*import (?:all )?([\w.]+)", re.M)


def roots():
    pending = ["Lifting.All"]
    seen = set()
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        prefix = name.split(".")[0]
        if prefix == "Mathlib":
            yield name
        elif prefix in sources:
            path = sources[prefix].joinpath(*name.split(".")).with_suffix(".lean")
            pending.extend(imports.findall(path.read_text(encoding="utf-8")))


if __name__ == "__main__":
    # Ask Lake to materialize the lockfile's revisions before inspecting imports.
    subprocess.run(["lake", "build", "cache"], cwd=root, check=True)
    subprocess.run(["lake", "exe", "cache", "get", *sorted(roots())], cwd=root, check=True)
