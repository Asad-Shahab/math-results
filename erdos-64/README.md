# Erdős #64: a finite bound with 12,224 vertices

There is a cubic simple graph on **12,224 vertices** with no cycle of length **4, 8, 16, 32, or 64**. In the notation of [Daniel Garcia's earlier bound](https://arxiv.org/abs/2609.04686), this proves $f(6)\le 12{,}224$, compared with the bound $f(6)\le 32{,}640$ given there.

**This is not a counterexample to [Erdős Problem #64](https://www.erdosproblems.com/64).** The problem asks about all power-of-two cycle lengths. The constructed graph has an [explicit 128-cycle](f6-12224/mixed-cycle128.txt).

## Construction and proof

Start with the [936-vertex cubic graph of girth 16](https://arxiv.org/abs/2511.07247v2) and the port assignment from the [14,040-vertex intermediate construction](f6-14040/README.md). Use [Garcia's replacement gadgets](https://arxiv.org/html/2609.04686v1#S3): put an H7 at each of 227 selected vertices and an H15 at each of the remaining 709. This gives $227\cdot7+709\cdot15=12{,}224$ vertices.

A simple cycle is either internal to one gadget or projects to a simple base cycle. Each gadget has three external edges, and a cycle that crosses the gadget boundary must use exactly two of them. This gives a lower bound on the expanded cycle's length from the port-to-port distances. Internal gadget cycles avoid all five forbidden lengths. Because the base is bipartite of girth 16 and each crossing block contributes at least three edges, only base cycles of lengths 16, 18, and 20 need a finite check. The checked lower bounds for those three lengths are 65, 69, and 77, respectively. See the [construction details](f6-12224/README-mixed.md) and [finite checks](f6-12224/FINITE_CERTIFICATE.md).

## Reproduction

The end-to-end [Lean theorem](f6-12224/FinalMixedMathlib.lean) is `F614040.Mixed.exists_cubic_12224_noPowersThrough64_mathlib`. Its axiom closure consists of `propext`, `Classical.choice`, and `Quot.sound` only. The [kernel audit](f6-12224/KERNEL-AUDIT.txt) covers the standalone and Mathlib statements. Run the standalone proof with Lean 4.35.0-rc2:

```sh
sh f6-12224/replay_mixed.sh
```

For the Mathlib version, check out [the pinned Mathlib commit](https://github.com/leanprover-community/mathlib4/tree/065356127b1dc0016f66b7283ce0ce2c4055aa55). In that checkout run `lake exe cache get Mathlib.Combinatorics.SimpleGraph.Paths Mathlib.Combinatorics.SimpleGraph.Finite`, then from this repository run `MATHLIB_PROJECT=/absolute/path/to/mathlib4 sh f6-12224/replay_mixed.sh`.

For the independent Python checks and graph export (Python 3.10+, Git and curl):

```sh
sh fetch-base.sh
python3 f6-12224/halves.py
python3 f6-12224/arc_check.py
python3 f6-12224/corroborate_mixed.py
python3 f6-12224/build_mixed.py --edges edges.txt --cycle128 cycle128.txt
cmp cycle128.txt f6-12224/mixed-cycle128.txt
```

The graph6 input is fetched from the authors' repository at a pinned revision and checked against its Git blob hash; it is not bundled here.
