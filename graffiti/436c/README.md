# Graffiti.pc #436c

For every connected finite simple graph $G$ on $n>3$ vertices,
$$
\alpha_2(G) \le k\,W+\Delta(G[D]).
$$

- $\alpha_2(G)$ is the largest size of a vertex set inducing maximum degree at most one.
- $k$ is the first step that produces a zero in the Havel–Hakimi reduction of the degree sequence.
- $W$ is the catalogue’s Welsh–Powell bound of the complement: equivalently, it is the largest $r$ for which at least $r$ vertices of $G$ have degree at most $n-r$.
- $D$ is the set of vertices $v$ whose closed neighborhood contains the closed neighborhood of some distinct vertex $u$. The maximum degree of an empty induced graph is taken as zero.

The four-vertex path attains equality: $\alpha_2=3$, $k=1$, $W=2$, and $\Delta(G[D])=1$.

## Prior work and scope

The question appears as #436c in the January 2012 listing of [Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/). [DeLaViña and Pepper, *Graffiti.pc on the k-independence number of a graph* (2012)](https://www.researchgate.net/publication/239522657_Graffitipc_on_the_k-independence), Theorems 2.1 and 2.3, established bounds that imply #436c when $k\ge 2$, when $G[D]$ has an edge, or when $D$ is empty. Their $WP(G)$ denotes the quantity called $W$ here.

The [written proof](PROOF.md) also covers the remaining case: $k=1$ and $D$ is nonempty but independent. The Lean theorem covers the full statement, not just that case.

## Lean verification

[Solution.lean](Solution.lean), theorem `WOW436c.conjecture436c`, was compiled and replayed with Lean `v4.35.0-rc2` and Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`. Its axiom closure is `propext`, `Classical.choice`, and `Quot.sound`. The SHA-256 of the checked source is `e971903ec75ee70ea20b530df5ec24add40da33dc7852b6207f9c539b7c4b49c`.

From the pinned Mathlib checkout, set `proof_dir` to the absolute path of this folder, then run:

```bash
lake exe cache get Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
export LEAN_PATH="$proof_dir${LEAN_PATH:+:$LEAN_PATH}"
lake env lean --trust=0 -DwarningAsError=true --root="$proof_dir" -o "$proof_dir/Solution.olean" "$proof_dir/Solution.lean"
lake env leanchecker --fresh --verbose Solution
```
