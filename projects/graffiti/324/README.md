# Graffiti.pc #324: both readings

Read [the two results and written proofs](graffiti-324-both-readings.md).

## Replay

With Elan installed, from this directory:

    lake update
    lake build
    lake env lean --trust=0 PrintedCounterexample.lean
    lake env lean --trust=0 Unbarred.lean

Lean and Mathlib are pinned to v4.35.0-rc2 (Mathlib commit 065356127b1dc0016f66b7283ce0ce2c4055aa55).
The two commands print the kernel axiom audit. The result for the unbarred
reading takes the ordinary Havel–Hakimi reduction trace as the residue evidence.
