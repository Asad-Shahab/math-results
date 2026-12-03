# Graffiti.pc #305: total domination and complement edge neighborhoods

Let $G$ be a finite connected simple graph of order $n>2$, and put $H=\overline G$. If $H$ has an edge, write $M=\max_{xy\in E(H)} |N_H(x)\cup N_H(y)|$. Then
$$
\gamma_t(G)\le \left\lceil\frac{2M}{3}\right\rceil .
$$
This is [Conjecture 305 in the original catalogue](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=179) on the domain where that maximum exists. For complete $G$, the catalogue expression has an empty maximum, and $\gamma_t(G)=2$. Equivalently, the all-graph extension with $M=0$ for an empty complement is $\gamma_t(G)\le\max(2,\lceil2M/3\rceil)$. Replacing the empty maximum by zero *without* that correction would make the assertion false.

**Proof.** Since a complement edge has both its endpoints in its neighborhood union, $2\le M\le n$. If $M=n$, the classical Cockayne–Dawes–Hedetniemi bound $\gamma_t(G)\le 2n/3$ gives the result. An elementary proof of that bound is given below, and the Lean proof includes it. Hence assume $t=n-M>0$. If $G$ has a universal vertex, it and any neighbor totally dominate, so the result holds.

For any two distinct nonadjacent vertices $v,x$ in $G$, the complement of $N_H(v)\cup N_H(x)$ in $V(G)$ equals $N_G(v)\cap N_G(x)$. Thus they have at least $t$ common neighbors. Fix $v$, which has a nonneighbor by the preceding case. Starting from $N_G(v)$, delete $t-1$ arbitrarily chosen vertices and then add $v$. The result totally dominates. The remaining neighbors dominate $v$; the added $v$ dominates its original neighbors; every nonneighbor has at least one of its $t$ common neighbors left. Hence
$$
\gamma_t(G)\le d(v)-t+2.
$$
Another total dominating set consists of $v$ and a chosen neighbor of every vertex outside $N_G(v)$, including $v$ itself. This gives $\gamma_t(G)\le n-d(v)+1$. Adding the two inequalities yields $2\gamma_t(G)\le M+3$, which implies the conjectured bound by integrality for every $M\ge2$ except $M=3$.

If $M=3$ and $\gamma_t(G)\ge3$, the two inequalities force $d(v)=n-2$ for every $v$. The complement is then a matching, and every complement-edge neighborhood union has size 2, contradicting $M=3$.

## Self-contained proof of the classical upper bound

Pass to a spanning tree $T$; a total dominating set in $T$ remains one in $G$. Write $L$ for the set of leaves of $T$ and $S$ for their neighbors. As $n>2$, the leaves are independent, and $|S|\le|L|$ because each leaf has one neighbor.

Root $T$ at a leaf. Color each vertex by the parity of half its depth, rounded down. Each vertex of degree at least two has a parent and a child, whose depths differ by two; they have opposite colors. Each vertex of degree one has a neighbor in $S$. Thus $S$ together with the vertices of either chosen color outside $S$ totally dominates. Taking the smaller gives a set of size at most $(n+|S|)/2\le(n+|L|)/2$. If $T$ is not a star, its nonleaves also totally dominate, and hence the total domination number is at most $n-|L|$. The smaller of those two bounds is at most $2n/3$. A star has total domination number two, also at most $2n/3$. $\square$

