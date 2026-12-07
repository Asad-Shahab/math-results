# Graffiti.pc Conjecture #384b

**Status: proved (computer-assisted; Lean-verified).** Announced January 2010 in Ermelinda DeLaViña’s [Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html).

Let $G$ be a finite connected simple graph with $n>2$ vertices, and let $t$ be the number of **distinct** values taken by the number of triangles through a vertex. Count zero if a vertex lies in no triangle. Then

```text
gamma_2$G$ <= floor(n - t/2).
```

Here a 2-dominating set is a set $D$ such that every vertex outside $D$ has at least two distinct neighbors in $D$.

- [Written proof and case guide](PROOF.md)
- [Complete Lean source archive](lean-384b.tar.xz) · [Statement](Statement.lean) · [Final theorem](AfterM20.lean)
- [Conventional proof and computational certificates](conventional-proof.zip) · [Checksums](SHA256SUMS)

## Rebuild the Lean proof

Install `leanprover/lean4:v4.10.0` (commit `c375e19f6b65`), Python 3 and `sha256sum`. From a copy of this directory:

```sh
sha256sum --quiet -c SHA256SUMS
tar -xf lean-384b.tar.xz
cd lean-384b
LEAN=/absolute/path/to/lean JOBS=2 python3 build_all.py /absolute/path/to/empty-output
```

The build uses only Lean and Std. No Mathlib or external solver is required. It compiles 3,102 source modules at `--trust=0`, checks the two theorem axiom reports, and checks that two false controls are rejected. The rebuild can take substantial time and memory.

The unconditional declaration is `WrittenOnTheWall384b.Reduction.catalogue_graffiti384b`. The equivalent `original_graffiti384b` uses the omission-set formulation. Both were kernel-checked and report only `propext`, `Classical.choice`, and `Quot.sound`. The final verification rebuilt the new modules from a fresh extraction against checked ancestors; it did not repeat all 3,102 modules in one invocation.
