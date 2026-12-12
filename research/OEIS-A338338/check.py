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
    "OMAStatements/S_oeis_a338338": "statements/oeis-a338338.lean",
    "OMAReductions/R_oeis_a338338_R1": "reductions/oeis-a338338.R1.lean",
    "Greedy": "proofs/oeis-a338338.R1.H1.lean",
}
modules = ["PurePhase"]
audits = {
    "PurePhase": ["Lozio.A338338." + name for name in
                  ("phase", "predecessor", "synchronized", "two_phases", "two_prime_prefix",
                   "criterion", "end_prefix", "end_criterion")],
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
