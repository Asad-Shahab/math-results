# Graffiti.pc #299: total domination and annihilation

**Theorem.** If $G$ is a finite connected simple graph with $n>2$ vertices, then $\gamma_t(G)\le a(G)+d$, where $d$ is the number of degree-two vertices, $\gamma_t$ is the smallest size of a set meeting every open neighborhood, and $a(G)$ is the largest size of a vertex set whose degree sum is at most $|E(G)|$.

The latter is exactly the sorted-degree definition, since the $k$ smallest degrees minimize the sum among $k$-vertex subsets. This proves [Conjecture 299 in the original catalogue](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=175), announced March 1, 2007. It does not settle the distinct general conjecture $\gamma_t\le a+1$.

## Transversals

An indexed family of $M$ triples on $N$ vertices has a transversal of size at most $(N+M)/4$, the Chvátal–McDiarmid/Tuza bound. Here is the deletion proof following [Thomassé and Yeo, Theorem 1](https://perso.ens-lyon.fr/stephan.thomasse/liste/strondom.pdf#page=2); it also works for repeated triples.

Induct on $N$. Choose a vertex of incidence at least three if there is one, deleting it and its incident edges and reducing $N+M$ by at least four. Delete isolated vertices without choosing them. If an edge contains an incidence-one vertex and an incidence-two vertex, choose the latter and delete both vertices and the two hit edges. If an edge consists of three incidence-one vertices, choose one and delete all three and the edge.

Otherwise every vertex belongs to exactly two edges. Form the dual cubic loopless multigraph, whose vertices are the indexed edges and whose links are the original vertices. Parallel links give a two-cycle; absent parallel links, choose a shortest simple cycle. On an even cycle of length $k$, choose $k/2$ alternating links and delete all $k$ cycle links and all $k$ cycle vertices. On an odd cycle choose $(k-1)/2$ alternating links and the third link at the unmatched cycle vertex. This third link goes outside the cycle, since it cannot be parallel to a cycle link or be a chord of a shortest cycle. Delete the $k+1$ relevant links and at least $k+1$ hit dual vertices. Each chosen point is thus paid for by four deleted points or edges, and no unhit edge contains a deleted point.

For arbitrary nonempty constraints $F_i$, trim long ones to triples and pad short ones with private filler points. Replace any selected filler by an original point of its constraint. This yields the bound $(N+M+\sum_i(3-|F_i|)_+)/4$.

## Domination

Write $L$ for the leaves, $S$ for the supports (their neighbors), and $R=V\setminus(L\cup S)$, with sizes $\ell,s,r$. Leaves are pairwise nonadjacent because the graph is connected and $n>2$. Each leaf belongs to exactly one support, so $s\le\ell$. A star is immediate: its center and any leaf dominate, and all $n-1\ge2$ leaves are affordable. In a nonstar the nonleaves totally dominate: a leaf has a nonleaf neighbor, and a vertex with only leaf neighbors would be the center of a star by connectivity. Thus $\gamma_t\le n-\ell$.

Take all supports. The remaining constraints are the supports $P$ and the vertices $Q\subseteq R$ that lack a support neighbor. Require the additional selected points in $R$ to meet $F_v=N(v)\cap R$ for each $v\in P\cup Q$. For $v\in P$, the nonleaf bound ensures $F_v\ne\varnothing$. For $v\in Q$, $F_v=N(v)$ has size at least two. Write $p=|P|$, $q=|Q|$, and $p_1,q_2$ for the numbers of size-one and size-two constraints in $P,Q$, respectively. Each $P$ singleton either contributes a degree-two vertex (one leaf neighbor) or uses an extra leaf beyond the one per support. The $Q$ pairs supply distinct degree-two vertices outside $P$. This gives $p_1+q_2+s\le\ell+d$.

Let $r_1$ count the vertices of $R$ that neighbor $S$, so $q=r-r_1$. Applying the padded bound to all constraints uses at most $(r+2p+p_1+q+q_2)/4$ extra vertices. Alternatively take all $r_1$ neighbors of $S$ in $R$, hitting every $P$ constraint, and apply the padded bound to the residual $Q$ constraints. This uses at most $r_1+(r-r_1+q+q_2)/4$ extra vertices. The weighted average with weights $2/3$ and $1/3$ bounds the smaller of these two costs, giving
$$
12\gamma_t\le12s+6r+4p+2p_1+3q_2\le6n+4\ell+3d,
$$
where the last step uses $p\le s\le\ell$ and the charging inequality.

## Annihilation

Let $m=|E(G)|$ and $h=n-\ell-d$. Distinct leaves have distinct incident edges, hence $\ell\le m$.

If $\ell+2d\le m$, the low-degree vertices all fit. The high-degree vertices are nonempty (otherwise $2m=\ell+2d\le m$, impossible), and their mean degree $D$ is at least three. Add the $k=\lfloor(m-\ell-2d)/D\rfloor$ cheapest high-degree vertices, whose total degree is at most $kD$. Since $2m=\ell+2d+hD$, this yields
$$
a(G)\ge\ell+d+k
=\left\lfloor\frac n2+\frac{\ell+d}2-\frac{\ell+2d}{2D}\right\rfloor
\ge\left\lfloor\frac n2+\frac\ell3+\frac d6\right\rfloor.
$$
The domination bound and integrality give $\gamma_t\le a+d$.

If $\ell+2d>m$, take all leaves and $\lfloor(m-\ell)/2\rfloor$ vertices of degree two. The degree-sum bound $2m\ge\ell+2d+3h$ yields
$$
a(G)+d\ge\ell+d+\left\lfloor\frac{m-\ell}{2}\right\rfloor
\ge\left\lfloor\frac{3(n+d)}4\right\rfloor.
$$
If $\ell\le n/2$, the first domination bound gives $\gamma_t\le2n/3+d/4\le3(n+d)/4$. Otherwise $\gamma_t\le n-\ell<n/2$. Both complete the proof.

