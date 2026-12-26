"""Regression checks for an external proof verdict with assertions enabled."""
from pathlib import Path
from subprocess import CompletedProcess
import runpy


def main():
    check = runpy.run_path(str(Path(__file__).with_name("verify_z4_cap128_oracle.py")))["verify_proof"]
    check(CompletedProcess([], 0, "c proof accepted\ns VERIFIED\n", ""))
    for code, out in [(1, "s VERIFIED"), (0, ""), (0, "s NOT VERIFIED"),
                      (0, "s VERIFIED\ns VERIFIED"), (0, "s VERIFIED\ns UNKNOWN")]:
        try:
            check(CompletedProcess([], code, out, ""))
        except ValueError:
            continue
        raise RuntimeError(f"Accepted bad verdict {(code, out)}")
    try:
        check(CompletedProcess([], 0, "s VERIFIED\n", "s\tUNKNOWN"))
    except ValueError:
        print("Checked one valid and six malformed DRAT verdicts")
    else:
        raise RuntimeError("Accepted conflicting status on stderr")


if __name__ == "__main__":
    main()
