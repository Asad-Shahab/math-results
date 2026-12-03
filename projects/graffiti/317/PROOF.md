# Graffiti.pc #317: well total domination from an induced-tree bound

**Theorem.** Let $G$ be a finite connected simple graph with more than one vertex. If its largest induced tree has at least $|E(\overline G)|$ vertices, then every inclusion-minimal total dominating set has minimum possible cardinality.

This is [Graffiti.pc Conjecture 317](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/wowiiaii.pdf#page=186), announced March 4, 2007. The complement in the hypothesis is essential.

**Proof.** Write $M=|E(\overline G)|$, and let $U$ induce a tree on $t\ge M$ vertices. The missing edges inside $U$ number $\binom t2-(t-1)=(t-1)(t-2)/2$. For $t\ge5$ this exceeds $t$, so $M\le t\le4$.

Let $S$ be any minimal total dominating set and write $s=|S|\ge2$. For each $v\in S$, minimality gives a vertex $w_v$ whose only neighbor in $S$ is $v$. These private witnesses are distinct. Write $b$ for the number of witnesses outside $S$. For an internal witness $w_v$, there are at least $s-2$ directed complement edges from $w_v$ to $S$; for an external witness there are $s-1$. The reversed edges at the external witnesses add another $b(s-1)$, distinct from every edge just counted since the second coordinates of those edges lie in $S$. Consequently
$$
s(s-2)+sb\le 2M\le8.
$$
If $s\ge5$ this is impossible. If $s=3$, either all witnesses are outside, or an internal witness and the requirement that $G[S]$ have no isolated vertices force $G[S]$ to be a three-vertex path. Only its center can have a private witness inside $S$, so $b\ge2$, again impossible.

If $s=4$, the inequality forces $M=4$ and $b=0$. The distinct witnesses then fill $S$, making every vertex there have exactly one neighbor in $S$. Thus $G[S]$ consists of two disjoint edges and all four missing edges of $G$ lie inside $S$. Every vertex outside $S$ is universal. But $t=4$: the induced tree cannot equal $S$, and if it includes a universal vertex, the other three must be pairwise nonadjacent to avoid a triangle. No such triple exists, since all missing edges lie inside $S$ and an independent set in two disjoint edges has at most two vertices. This is a contradiction.

Hence every minimal total dominating set has size two, and no smaller total dominating set exists in a nonempty loopless graph. $\square$

