# Full proof of Graffiti.pc #436c

The notation is defined in the [project README](README.md).
Let G be connected, with n > 3. Let D be the set of vertices v for which
N[u] ⊆ N[v] for some u ≠ v. Denote by w the Welsh–Powell invariant of
the complement under the catalogue's degree-sequence definition:
w is the largest r such that at least r vertices of G have degree ≤ n−r.
Let k be the first Havel–Hakimi step producing a zero. We prove
α₂(G) ≤ k w + Δ(G[D]).

Take any 2-independent set S, of size s, and put t=n−s. Every vertex
of S has degree at most t+1. For s≥2, all s of these degrees are at
most n−ceil(s/2), so w≥ceil(s/2). The same w≥ceil(s/2)
for s≤1 follows from w≥1. This settles k≥2.

If k=1, there is a leaf, and the maximum degree Δ is at least the
number h of nonleaves: the first Havel–Hakimi step removes one of the
h nonleaves and must hit all h−1 others before decrementing a leaf.
The removed vertex is a nonleaf since a connected graph on n>3 has a
vertex of degree ≥2. Every vertex of degree ≥h is a support, since
it has at most h−1 nonleaf neighbors. Hence a maximum-degree vertex
W is a support and belongs to D. If G[D] has an edge, then Δ(G[D])≥1
and the degree bound t+1 on all s selected vertices gives w≥s−1,
as needed.

It remains that D is independent. Suppose w<s. Then t≥1, since S
cannot be the whole connected graph on n>3. Call a vertex of S
saturated when its degree is t+1. At least one is saturated: if not,
the s vertices of S verify w≥s. Every saturated vertex is adjacent
to all outside vertices and has a unique neighbor u in S. It belongs
to D because N[u] ⊆ N[v] (u has no other neighbor in S). Thus there
are no vertices of D outside S, since they would be adjacent to
the saturated vertex.

If there were a leaf outside S, it would have to be adjacent to
every saturated vertex, so there could be only one saturated vertex.
Then the s−1 unsaturated vertices of S and the outside leaf, of
degree 1≤t, would verify w≥s, a contradiction. Consequently all
leaves are in S. Also every leaf's support is in D and therefore in S.
In particular W∈S and its degree Δ≤t+1. As all t outside vertices
are nonleaves and h≤Δ≤t+1, S contains at most one nonleaf, namely W.
All leaves are therefore adjacent to W, and 2-independence implies
there is just one leaf. Now s=2. The leaf and any vertex distinct
from it and its support have degree ≤n−2, giving w≥2 after all.

