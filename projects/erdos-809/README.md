# Erdős Problem 809

## The seven-cycle case of the Burr–Erdős–Graham–Sós conjecture

For a graph $H$, let $f(n,e,H)$ be the fewest colors used in an edge-coloring of an $n$-vertex graph with at least $e$ edges in which every copy of $H$ is rainbow: its edges all have different colors. The conjecture predicts that for every fixed $k\ge3$,

$$
f\left(n,\left\lfloor n^2/4\right\rfloor+1,C_{2k+1}\right)
=\left(\tfrac18+o(1)\right)n^2.
$$

Asad Shahab proved the $C_7$ case ($k=3$). The cases $k\ge4$ are due to Bucić, Chen and Ma. The standalone Lean project combines the two proofs to cover the full range. Its seven-cycle argument uses an exact rational certificate on colored five-vertex graphs.

- [Paper: *The Burr–Erdős–Graham–Sós conjecture for the seven-cycle*](https://arxiv.org/abs/2609.38286)
- [Lean project, proof, certificate, and build instructions](https://github.com/Asad-Shahab/erdos-809-lean)
- [Palomar record: PALOMAR-2026-10-09-000006, version 1](https://palomar-registry.org/entry?id=PALOMAR-2026-10-09-000006&version=1)

The formalization is maintained in the standalone repository rather than duplicated here.
