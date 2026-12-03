# Sharp factor 2 for Graffiti.pc #302

In [Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/), Graffiti.pc #302 proposed a bound on the total domination number $\gamma_t$. Let $E$ be the minimum, over roots, of the number of vertices at even distance, including the root. Let $f$ count the vertices whose open neighborhood in the complement has maximum independence number among all such neighborhoods. For all finite connected simple graphs on more than two vertices, the inequality γₜ ≤ c(E+f) holds if and only if c ≥ 2. The same optimal constant holds without f. Every c < 2 fails already with f = 1.

This is a quantitative follow-up, not the first disproof of the original coefficient-one conjecture. [vjdad4m’s November 26, 2026 Lean counterexample](https://github.com/vjdad4m/maths/blob/70f201a1ff598de6eb4a0832a6c4abc516f3c5c4/graffiti-302/Counterexample302.lean) used 22 vertices. The sharp factor is proved here with an infinite family; no priority or minimum-counterexample-order claim is made.

## Proof

The even-distance vertices about a minimizing root form a dominating set: every odd-distance vertex has a neighbor one step closer to the root. Add one neighbor of each even-distance vertex to obtain a total dominating set of size at most $2E$. This proves the upper bound for both denominators.

For sharpness, take $r,y,t$ and $m\ge3$ disjoint groups $p_i,e_i,q_i,a_i,b_i$. Make $K=\{y\}\cup\{a_i,b_i:1\le i\le m\}$ a clique. Add $yt$ and, for each $i$, the six edges $rp_i,yp_i,p_ie_i,e_iq_i,e_ia_i,q_ib_i$.

- **Total domination is $2m+1$.** The open neighborhoods of $t$, all $e_i$, and all $q_i$ are respectively $\{y\}$, $\{p_i,q_i,a_i\}$, and $\{e_i,b_i\}$. They are pairwise disjoint, so all $2m+1$ demands require distinct dominators. The set consisting of $y$ and all $p_i,e_i$ attains the bound.
- **The root has $m+2$ vertices at even distance.** They are $r,y$, and all $e_i$. Every $p_i$ is at distance one and all remaining vertices are at distance three. Thus $E\le m+2$.
- **The frequency is one.** The clique $K$ has $2m+1$ vertices. A clique containing $r$ has at most $m+1$ vertices, and a clique containing any other vertex outside $K$ has at most four. Thus $K$ is the unique clique of size at least $2m+1$. A vertex attaining this local independence in the complement must have every member of $K$ in its open complementary neighborhood. Only $r$ qualifies.

Consequently

$
\frac{\gamma_t(G)}{E+f(\overline G)}
\;\ge\;\frac{2m+1}{m+3}
\;=\;2-\frac5{m+3}.
$

The family has order $5m+3$, so the same construction defeats every smaller multiplier at arbitrarily large orders.

## Lean verification

In [Optimal302.lean](Optimal302.lean), `Optimal302.two_term_multiplier_iff` proves the exact characterization for E+f and `Optimal302.even_only_multiplier_iff` for E. The theorem `Optimal302.sharp_frequency_one` gives lower-bound witnesses with frequency one. Both directions use the same formal definitions. `Factor302` proves the family quantities directly for arbitrary m, not by finite enumeration.

Use Lean `leanprover/lean4:v4.35.0-rc2` and Mathlib `065356127b1dc0016f66b7283ce0ce2c4055aa55`. With `proof_dir` the absolute directory containing these files, run from the pinned Mathlib checkout after running `lake exe cache get`:

```bash
export LEAN_PATH="$proof_dir${LEAN_PATH:+:$LEAN_PATH}"
for name in Graffiti302Even Factor302 Optimal302; do
  lake env lean --trust=0 -DwarningAsError=true --root="$proof_dir" -o "$proof_dir/$name.olean" "$proof_dir/$name.lean"
done
lake env leanchecker --fresh --verbose Optimal302
```

The checked endpoints use only `propext`, `Classical.choice`, and `Quot.sound`. Source SHA-256 for `Optimal302.lean`: `fbeae057445185bd881c87ffa0c108558d6fba7d284b7a87b7922573040a3b26`.
