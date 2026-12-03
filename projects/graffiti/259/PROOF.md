# A proof of Graffiti.pc Conjecture 259

[Original catalogue, Conjecture 259](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html), announced February 23, 2007.

Let \(G\) be a finite simple connected graph with at least two vertices. Let \(M\) be the set of vertices of maximum degree, and put \(B=N_G(M)\setminus M\). Let \(t\) be the total domination number and \(L\) the maximum number of leaves of any spanning tree. We prove \(2|B|\le tL\).

Write \(n=|V(G)|\), \(b=|B|\), \(m=|M|\), and \(\Delta=\Delta(G)\). We have \(t,L\ge2\). Also \(\Delta\le L\): retain all edges of a star centered at a maximum-degree vertex in a spanning tree, and use the tree identity
\[
\ell(T)=2+\sum_{\deg_T(v)\ge3}(\deg_T(v)-2).
\]

We first show \(n+2\le L+2t\). Take a minimum total dominating set \(S\), span each component on \(S\) by a tree, and attach each vertex outside \(S\) by one edge to \(S\). Each component on \(S\) has at least two vertices, so \(S\) remains total dominating in the resulting forest and in any spanning-tree extension \(T\). Thus the open neighborhoods of \(S\) in \(T\) cover all \(n\) vertices, giving degree sum at least \(n\) on \(S\). The degree sum outside \(S\) is at most \(n-2\) by handshaking and at least \(2(n-t)-L\), since a nonleaf has degree at least two. This gives the claimed order bound.

If \(m=1\), then \(b=\Delta\le L\), so the result follows. Otherwise \(b\le n-2\le L+2t-4\). If \(t=2\), this again gives \(b\le L\). If \(L\ge4\), then \(2b\le2L+4t-8\le tL\) because \((t-2)(L-4)\ge0\). If \(\Delta\le2\), each vertex of \(B\) has degree strictly below \(\Delta\), so by connectivity it has degree one. Such vertices are leaves of every spanning tree, so \(b\le L\).

It remains to treat \(\Delta=L=3\), \(t\ge3\). Suppose \(2b>3t\). Let \(e\) be the number of edges between \(M\) and \(B\). We have \(b\le e\le3m\), and \(m+b\le n\le2t+1\). By integrality, \(4b\ge6t+2\), so
\[
0\le 3m-b\le3n-4b\le1.
\]
The difference \(3m-e\) counts twice the edges internal to \(M\), hence \(M\) is independent. The difference \(e-b\) counts the total excess above one neighbor in \(M\) per vertex of \(B\), hence there is at most one vertex of \(B\) with more than one neighbor in \(M\).

Choose two distinct vertices in \(M\). Their stars have at most one common vertex and are individually trees. Their union, with all other vertices isolated, is acyclic, so extends to a spanning tree retaining degree three at both chosen centers. The tree identity forces at least four leaves. This contradicts \(L=3\) and completes the proof.
