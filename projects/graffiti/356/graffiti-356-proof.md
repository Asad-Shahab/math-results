# Written on the Wall II, Conjecture 356

Ermelinda DeLaViña's Graffiti.pc conjecture (February 18, 2009) asks whether, in every finite tree \(T\) with at least three vertices, the total domination number is at least the number of centers times the mean of the positive distances to the set of leaves. The following proves the full conjecture, with the constant 2 in place of the number of centers.

## Theorem

Let \(T\) have diameter \(D\), let \(L\) be its leaves, and put
\[
 A=\frac{\sum_{v\notin L}d(v,L)}{|V(T)\setminus L|}.
\]
Then
\[
 A\le\frac{\lfloor D^2/4\rfloor}{D-1}
 \quad\text{and}\quad
 2A\le\left\lceil\frac{D+1}{2}\right\rceil\le\gamma_t(T).
\]
The first bound is attained by the path of diameter \(D\).

## Proof

Take a diameter path \(P=p_0,\ldots,p_D\). Its endpoints are leaves, since an additional neighbor of either endpoint would extend the path. Every vertex of the tree has at most two neighbors on \(P\): the only possible neighbors of a vertex on \(P\) are its predecessor and successor, and an off-path vertex has at most one neighbor on \(P\), by acyclicity. Consequently any total dominating set, which must give every vertex of \(P\) a neighbor, has size at least \(\lceil(D+1)/2\rceil\).

For the \(D-1\) internal vertices of \(P\), bound distance to the nearest leaf by \(\min(i,D-i)\) at index \(i\). These upper bounds sum to \(\lfloor D^2/4\rfloor\), so their mean is \(B=\lfloor D^2/4\rfloor/(D-1)\).

Every component off \(P\) attaches to a unique \(p_i\), since two attachments would create a cycle. Root that component away from \(p_i\). A vertex of depth \(h\) from \(p_i\) has distances \(h+i\) and \(h+D-i\) to the two endpoints; neither can exceed \(D\). Thus \(h\le\min(i,D-i)\le\lfloor D/2\rfloor\).

Fix a linear order on the original leaves and assign each off-path vertex to its earliest descendant leaf, counting a leaf as its own descendant. Every off-path subtree has a descendant leaf: a terminal vertex of the rooted subtree has only its parent as a neighbor in the original tree. If a vertex is assigned to a leaf \(\ell\), every vertex between it and \(\ell\) is also assigned to \(\ell\): the available leaves only shrink as we move toward \(\ell\), but \(\ell\) remains available. Hence each nonempty group assigned to \(\ell\) is a consecutive segment ending at \(\ell\). After removing \(\ell\), a segment of \(m>0\) vertices has distances \(1,2,\ldots,m\) to \(\ell\). Its mean distance to the nearest leaf is therefore at most \((m+1)/2\le\lfloor D/2\rfloor/2\le B\). The first inequality uses that the shallowest off-path vertex has depth at least one, and the full segment has \(m+1\) vertices. All nonleaves are partitioned by these segments and the interior of \(P\), so \(A\le B\).

If \(D=2r\), then \(2B=2r^2/(2r-1)\le r+1\); if \(D=2r+1\), then \(2B=r+1\). These give \(2A\le\lceil(D+1)/2\rceil\). In the path itself the distance to the nearest leaf is exactly \(\min(i,D-i)\), establishing sharpness of the average bound.

Finally, the center of a finite tree consists of the midpoint vertices of a diameter path, and so contains at most two vertices. To see this directly, a vertex projecting to \(p_i\) at depth \(h\) has eccentricity at least \(h+\max(i,D-i)\). For a midpoint \(p_m\), \(m=\lfloor D/2\rfloor\), its distance to that vertex is \(|m-i|+h\le\lceil D/2\rceil\) by \(h\le\min(i,D-i)\). A center must therefore lie on \(P\) at a midpoint. This completes the conjecture.

Source: [Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html), conjecture 356 and definition 109 in the associated data files. No priority claim is made.
