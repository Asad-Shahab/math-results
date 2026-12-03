# A proof of Graffiti.pc Conjecture 260

[Original catalogue, Conjecture 260](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=151), announced February 23, 2007.

Let \(G\) be finite, connected, simple, and of order \(n\ge2\). Write \(M\) for its peripheral vertices, namely the vertices of maximum eccentricity or, equivalently, the endpoints of pairs realizing the diameter. Write \(B=N_G(M)\setminus M\), \(m=|M|\), \(b=|B|\), \(t=\gamma_t(G)\) for the total domination number, and \(L\) for the maximum spanning-tree leaf count. We show \(2b\le tL\).

We have \(t,L,m\ge2\), and \(\Delta(G)\le L\) because retaining a full maximum-degree star in a spanning tree yields at least that many leaves. Also \(n+2\le L+2t\). To see this, choose a minimum total dominating set \(S\), span each component of \(G[S]\) by a tree, attach each outside vertex once to \(S\), and extend the resulting forest to a spanning tree \(T\). The set \(S\) still totally dominates \(T\), so its degree sum is at least \(n\). The complement's degree sum is at most \(n-2\) by handshaking and at least \(2(n-t)-L\) by counting leaves.

Because \(b\le n-m\le n-2\), if \(t=2\) we get \(b\le L\). If \(L\ge4\), then \(2b\le2L+4t-8\le tL\) by \((t-2)(L-4)\ge0\). If \(\Delta(G)\le2\), the connected graph is a path or a cycle; a path has only its endpoints peripheral, and a cycle has every vertex peripheral. In either event \(b\le2\).

It remains to treat \(L=3\) and \(t\ge3\), with all degrees at most three. Suppose \(2b>3t\). If \(e\) counts the edges between \(M\) and \(B\), then \(b\le e\le3m\), and \(m+b\le n\le2t+1\). Therefore \(0\le 3m-b\le3n-4b\le1\). Moreover,
\[
3m-b=\sum_{u\in M}(3-\deg_G(u)) + 2|E(G[M])| +(e-b).
\]
Each term is nonnegative. Hence \(M\) is independent, at most one of its vertices has degree below three, and at most one member of \(B\) has two or more neighbors in \(M\).

If two members of \(M\) have degree three, their stars meet in at most one vertex. Extend their acyclic union to a spanning tree. A tree with two degree-three vertices has at least four leaves, since the number of leaves equals two plus the sum of \(\deg(v)-2\) over vertices of degree at least three. This contradicts \(L=3\).

Otherwise \(M=\{a,z\}\) has degrees three and two, respectively. The degree deficit of one exhausts the budget, so their neighborhoods \(A=\{u,v,w\}\) and \(C=\{x,y\}\) are disjoint and \(b=5\). Now \(10>3t\) forces \(t=3\); hence \(n\le7\) and the seven named vertices exhaust the graph. The diameter is realized by \(a,z\), as they are the only peripheral vertices. Its value is at most three: connectedness supplies an edge between \(A\) and \(C\). Every nonperipheral vertex thus has eccentricity at most two. Taking distances to \(z\) and \(a\), respectively, shows that every vertex of \(A\) has a neighbor in \(C\) and vice versa.

If a vertex of \(A\) meets both vertices of \(C\), it and \(a\) are adjacent degree-three vertices without a common neighbor. Their full stars form a tree, and extending it again gives at least four leaves. If there is no such vertex, there are exactly three cross edges. After renaming, these are \(xu,xv,yw\). The vertex \(x\) already has three neighbors, and \(y\)'s only neighbors are \(z,w\): it cannot meet \(a\), add a further cross edge, or meet the saturated \(x\). The vertex \(z\) meets neither \(u\) nor \(v\). Thus, for \(y\) to be within two of both \(u,v\), the vertex \(w\) would have to meet both, in addition to \(a,y\), contradicting its degree bound. Both cases are impossible, completing the proof.
