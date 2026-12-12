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
    "OMAStatements/S_oeis_a257904": "statements/oeis-a257904.lean",
    "OMAReductions/R_oeis_a257904_R1": "reductions/oeis-a257904.R1.lean",
}
modules = ["Bounds", "Uniform", "Finite", "Sparse", "Rises", "Energy", "Certified"]
audits = {
    "Bounds": ["Lozio." + name for name in ("hits", "density", "intervals", "both_signs")],
    "Uniform": ["Lozio.uniform_iff"],
    "Finite": ["Lozio.finite_test"],
    "Sparse": ["Lozio.sparse_at", "Lozio.sparse_iff"],
    "Rises": ["Lozio." + name for name in ("rise_count", "rise_density", "early_vertex")],
    "Energy": ["OMA.R_oeis_a257904_R1_H2_R1." + name for name in ("positive", "main")],
    "Certified": ["Lozio.sharp_cases"],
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
                if ("'" + decl + "' depends on axioms: [propext, Classical.choice, Quot.sound]") not in result.stdout.replace('\n', ' '):
                    raise RuntimeError("Inspect the axiom report for " + decl)


if __name__ == "__main__":
    check()
