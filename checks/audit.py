"""Check the statement boundary, dependencies and the complete theorem audit."""
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys


def require(ok, msg):
    if not ok:
        raise SystemExit(msg)


def output(*args):
    return subprocess.check_output(args, text=True).strip()


def check_packages():
    for package in json.loads(Path("lake-manifest.json").read_text())["packages"]:
        path = Path(".lake/packages") / package["name"]
        require(output("git", "-C", path, "rev-parse", "HEAD") == package["rev"],
                f"revision mismatch in {path}")
        require(not output("git", "-C", path, "status", "--porcelain", "--untracked-files=no"),
                f"tracked changes in {path}")


def check_files():
    names = output("git", "ls-files", "-z", "--cached", "--others", "--exclude-standard").strip("\0").split("\0")
    manifest = [line[66:] for line in Path("SHA256SUMS").read_text().splitlines()]
    require(sorted(manifest) == sorted(set(names) - {"SHA256SUMS"}), "unexpected file set")
    email = re.compile(r"[a-z0-9._%+-]+@[a-z0-9.-]+\.[a-z]{2,}", re.I)
    for name in names:
        path = Path(name)
        require(not path.is_symlink(), f"unexpected symlink {name}")
        data = path.read_text().replace("nmartini.dev@gmail.com", "")
        require(not email.search(name + "\n" + data), f"unexpected email in {name}")
    require([n for n in names if n.endswith(".lean")] == ["Jumps.lean"], "update module list")
    print("Release file set and hygiene scan passed")


def prepare(tmp):
    check_files()
    upstream = (tmp / "263.txt").read_bytes()
    require(hashlib.sha256(upstream).hexdigest() ==
            "4dda66e4f5df7d2613f1f4c05897514700c26aa1c4a02e2140b49136804d98ea",
            "unexpected upstream file")
    text = upstream.decode()
    defs = [text.split("def " + n + " ", 1)[1].split("\n\n", 1)[0]
            for n in ("IsIrrationalitySequence", "IsWeakIrrationalitySequence")]
    goal = text.split("theorem erdos_263.parts.i : ", 1)[1].split(" := by", 1)[0]
    template = Path("checks/Alignment.lean.in").read_text()
    for block in ("def IsIrrationalitySequence " + defs[0],
                  "def IsWeakIrrationalitySequence " + defs[1], "example : " + goal + " ↔"):
        require(block in template, "upstream statement mismatch")
    src = Path("Jumps.lean").read_text()
    names = re.findall(r"^theorem (\w+)", src, re.M)
    require(len(names) == len(set(names)) == 11, "unexpected public theorem set")
    audit = "import Jumps\n"
    audit += "".join(f"#print axioms Erdos263.{n}\n" for n in names)
    forbidden = r"\b(sorry|admit|native_decide|axiom|unsafe|implemented_by|extern)\b"
    require(not re.search(forbidden, src + template + audit), "untrusted Lean source")
    (tmp / "Audit.lean").write_text(audit)
    (tmp / "Alignment.lean").write_text(template)
    print("Exact upstream comparison and Lean source scan passed")


def audit_result(tmp):
    names = re.findall(r"^#print axioms (\S+)", (tmp / "Audit.lean").read_text(), re.M)
    lines = (tmp / "axioms.txt").read_text().splitlines()
    require(len(names) == len(lines), "incomplete axiom report")
    for name, line in zip(names, lines):
        match = re.fullmatch(r"'" + re.escape(name) + r"' depends on axioms: \[([^]]+)\]", line)
        expected = {"propext"} if name == "Erdos263.Amono" else {"propext", "Classical.choice", "Quot.sound"}
        require(match and set(match[1].split(", ")) == expected, f"unexpected dependencies of {name}")
    print(f"Checked {len(names)} public theorems")


if __name__ == "__main__":
    if sys.argv[1] == "prepare":
        prepare(Path(sys.argv[2]))
    else:
        check_packages()
        audit_result(Path(sys.argv[2]))
