# Erdős–Gyárfás finite avoidance bound

The construction gives a simple cubic graph on exactly **14,040 vertices**
with no cycles of lengths **4, 8, 16, 32 or 64**. Thus (f(6)\le14{,}040).
This graph has a cycle of length 128; the unrestricted Erdős–Gyárfás
conjecture is not disproved.

## Mathematical proof

Let G be a simple cubic graph of girth at least g. In each component choose
a cycle of length greater than g. Such a cycle exists: the endpoint of a
longest simple path has three distinct neighbors on that path. The two
neighbors other than its path predecessor give cycles of different lengths,
each at least g. Direct the chosen cycle around itself and, at each other
vertex, choose a neighbor decreasing distance to that directed cycle. The
chosen-neighbor functional graph has no directed cycle of length at most g.
Every g-cycle of G must therefore have a vertex where the chosen edge is
neither incident edge of the cycle. Indeed, otherwise chosen-neighbor
iteration stays within its g vertices and repeats within g steps.

Replace each vertex of G by Garcia's 15-vertex H15, attaching its three
incident edges bijectively to ports 14,7,0 with port 14 assigned to the
chosen neighbor. This preserves simplicity and cubicity. A simple cycle
that crosses an H15 boundary uses exactly two of the three cut edges at
each H15 it visits, since crossings of a cut have even cardinality.
So it visits each gadget in a single block, and projects to a simple base
cycle of some length m. Paths between ports have length at least three;
between ports 7 and 0, at least five. The new cycle has length at least
4m, and a length-g base cycle has the escape above and expands to length
at least 4g+2. The internal H15 cycles have lengths
3,5,6,7,9,10,11,12,13,14,15 (direct enumeration), so none has length a
power of two. Any H15 path of length zero is irrelevant because a
crossing block uses distinct ports.

Use the explicitly supplied 936-vertex graph of girth 16 for G. The
concrete chosen-neighbor functional graph has one directed 312-cycle and
rank at most 6 off that cycle. It gives the desired 14040-vertex graph.

## Provenance

* Daniel Garcia, *Small graphs without power-of-two cycles*,
  [arXiv:2609.04686v1](https://arxiv.org/abs/2609.04686v1), H15 construction
  and earlier upper bound 32640.
* Exoo, Goedgebeur, Jooken, Stubbe and Van den Eede,
  [arXiv:2511.07247v2](https://arxiv.org/abs/2511.07247v2), cubic graph
  used as G. [Supplied graph6](https://github.com/AGT-Kulak/smallRegGirthGraphs/blob/main/genLifts/data/graphs/cage/n936_k3_g16.g6),
  Git blob SHA-1 `ba62a0fafeb60306776c113c9705d12115f50ed4`.

## Verification

Run `python3 verify.py` for the standalone base graph and orientation
check. This script checks all 1404 base edges for disjoint sets of vertices
reachable within 7 steps on opposite sides of that edge. A simple cycle
of length at most 15 would give two such paths meeting at a midpoint of
the alternate route. It independently enumerates all 6786 base 16-cycles
and verifies that each has an escape. Run
`python3 build_expanded.py --edges edges.txt --cycle128 newcycle.txt`
to reconstruct the cubic graph and check the 128-cycle; vertex labels are
15 times its base vertex plus its H15 vertex. Python 3.10+ and git suffice.

Run `./lean_check.sh` with Lean 4.35.0-rc2 (or set LEAN_BIN to its path).
This is pure Lean core, no Lean dependencies other than the standard
distribution, no native_decide, and no admitted statements. CPU time for
the large BaseChecks finite replay is several minutes. Independent source
imports are purely local. Final theorem axioms are printed by Lean.

The final checked theorem is
`F614040.exists_cubic_14040_noPowersThrough64` in `Final.lean`.
Its vertex type is literally `Fin 14040`, and it asserts symmetry,
irreflexivity, exactly three distinct neighbors per vertex, and exclusion
of distinct-vertex closed cycles of length `2^k` for `2 ≤ k ≤ 6`.
The full axiom audit reports only `propext`, `Classical.choice`,
and `Quot.sound`. The general girth-g statement is proved in prose
above; the formal result uses the concrete base data.

## Mathlib interface

`MathlibWitness.lean` states the same bound with `SimpleGraph`, `IsRegularOfDegree` and `Walk.IsCycle`. Its end-to-end theorem uses only the three standard axioms. The stock Lean checker above remains independent of Mathlib.

For the adapter, use Lean `v4.35.0-rc2` and a Mathlib Lake project whose manifest pins `065356127b1dc0016f66b7283ce0ce2c4055aa55`. Run `lake build +Mathlib.Combinatorics.SimpleGraph.Paths` in that project, then capture `lake env printenv LEAN_PATH` there. With the stock proof objects available, from their directory run `LEAN_PATH=.:$MATHLIB_LEAN_PATH lean /absolute/path/to/MathlibWitness.lean`, using the captured value as `MATHLIB_LEAN_PATH`.
