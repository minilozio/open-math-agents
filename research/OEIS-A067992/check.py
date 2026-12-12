"""Lozio. Rebuild the modules in a clean temporary directory and audit their axioms."""
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

here = Path(__file__).resolve().parent
repo = Path(sys.argv[1]).resolve() if len(sys.argv) > 1 else here.parents[1]
fc = repo / ".oma" / "formal-conjectures"
prerequisites = {
    "OMAStatements/S_oeis_a067992": "statements/oeis-a067992.lean",
    "OMAReductions/R_oeis_a067992_R2": "reductions/oeis-a067992.R2.lean",
}
modules = ["Chronology", "TriangleCount"]
audits = {
    "Chronology": ["Lozio.A067992." + name for name in
                   ("before_departure", "trapped", "larger_return")],
    "TriangleCount": ["Lozio.A067992." + name for name in
                      ("square_budget", "triangular_count", "row_exclusion")],
}


def check():
    lib = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=fc, text=True)
    lib = os.pathsep.join(str((fc / p).resolve()) for p in lib.strip().split(os.pathsep) if p)
    with tempfile.TemporaryDirectory() as tmp:
        env = dict(os.environ, LEAN_PATH=tmp + os.pathsep + lib,
                   ELAN_TOOLCHAIN=(fc / "lean-toolchain").read_text().strip())
        for name in [*prerequisites, *modules]:
            print("Checking", name, flush=True)
            file = Path(tmp) / (name + ".lean")
            file.parent.mkdir(exist_ok=True, parents=True)
            if name in prerequisites:
                shutil.copyfile(repo / prerequisites[name], file)
            else:
                source = (here / file.name).read_text()
                file.write_text(source + '\n' + ''.join('#print axioms ' + decl + '\n'
                                                        for decl in audits[name]))
            result = subprocess.run(["lean", "-o", name + ".olean", name + ".lean"],
                                    cwd=tmp, env=env, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, text=True)
            print(result.stdout.strip(), flush=True)
            result.check_returncode()
            for decl in audits.get(name, []):
                report = " ".join(result.stdout.split())
                if "'" + decl + "' depends on axioms: [propext, Classical.choice, Quot.sound]" not in report:
                    raise RuntimeError("Inspect the axiom report for " + decl)


if __name__ == "__main__":
    check()
