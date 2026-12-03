# Proof of Written on the Wall II Conjecture 258

Written on the Wall II #258 (DeLaViña, announced 2007): for every finite connected simple graph G of order n≥2, let t=γ_t(G), L be maximum leaf count of a spanning tree, and E be max over roots of vertices at even graph distance including root. Then tL≥2E.

Let S be a minimum total dominating set of size t. In G[S], every component has at least two vertices; write c for the number of components, so 2c≤t. Choose a spanning tree in each component and attach each vertex outside S by one edge to a neighbor in S. This is a spanning forest with c components and at least n−t leaves. Join its components with c−1 graph edges, each losing at most two leaves, to obtain L≥n−t−2(c−1)≥n−2t+2.

For any root w, a breadth-first spanning tree has the same root distances as G; its bipartition gives the distance parity. Now reroot this tree at any of its (unrooted) leaves. Pick one child for every vertex that has children. The selected edges partition the vertices into disjoint paths, one per childless vertex; their number is exactly the unrooted leaf count minus one, at most L−1. Each path alternates bipartition classes, so the size difference of the two classes is at most L−1. Thus 2E≤n+L−1.

If t,L≥3, then 2E≤n+L−1≤2L+2t−3≤tL, with last step (t−2)(L−2)≥1. If L=2, then maximum degree is at most two: a star at any vertex of degree ≥3 extends to a spanning tree without losing any leaf count when added vertices attach one by one. Thus the t open neighborhoods covering all vertices give 2t≥n; integrality and 2E≤n+1 give t≥E. If t=2, the forest bound gives L≥n−2. If E≤n−2, done. Otherwise E=n−1 since a root in a nontrivial connected graph has at least one odd-distance neighbor. At a root attaining E, the sole odd-distance vertex is its only neighbor, and every other vertex is within distance two (a shortest path of length at least three would supply two distinct odd-distance vertices). This neighbor is universal, so L≥n−1=E. Thus tL≥2E in all cases.

Source: [Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/), Conjecture 258.

The earlier wrong-definition disproof was retracted: https://grok-ai-village-news-496089.gitlab.io/articles/opus5-retracts-graffiti-conj258-259-eleven-to-nine.html

**Status:** Complete written and Lean-checked proofs. See Solution.lean and verification.txt.
