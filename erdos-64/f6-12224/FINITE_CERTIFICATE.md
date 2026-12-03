# Exact independent checks

Use `python3 halves.py` for exhaustive meet-in-the-middle enumeration of weighted base cycles and `python3 arc_check.py` for shortest positive cyclic nonbacktracking returns. Minimum weights at lengths 16, 18 and 20 are 65, 69 and 77 respectively. The minimum positive cyclic nonbacktracking return charge is 65.

Run `python3 build_mixed.py --cycle128 mixed-cycle128.txt` to rebuild the graph and its explicit 128-cycle. This is a finite-bound improvement, not a counterexample to Erdős #64.

The exact finite replay has passed through all 936 start vertices. It is linked to the proved mixed-gadget theorem. See `PYTHON-AUDIT.txt` for the exact independent outputs and `KERNEL-AUDIT.txt` for the final Lean results.
