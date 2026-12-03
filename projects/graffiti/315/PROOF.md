# Graffiti.pc #315: pendant independence and well total domination

**Theorem.** If $G$ is a finite connected simple graph with more than one vertex and its independence number equals the number of leaves, then every minimal total dominating set is minimum. This is [Graffiti.pc Conjecture 315](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html), announced March 4, 2007.

**Proof.** The two-vertex graph is immediate. For at least three vertices, no two leaves are adjacent: if two leaves were adjacent they would constitute an entire component. Thus the leaves form an independent set. If a nonleaf were adjacent to no leaf, adding it to all the leaves would give a larger independent set, a contradiction. Therefore every nonleaf has a leaf neighbor and is forced into every total dominating set.

If there are at least two nonleaves, every nonleaf has a nonleaf neighbor. Indeed, a vertex whose neighbors are all leaves can have no further vertices in its component, making it the only nonleaf. Each leaf has a nonleaf neighbor, so the set of all nonleaves itself totally dominates. Since every total dominating set contains it, it is the unique minimal one. If there is just one nonleaf, the graph is a star, and every minimal total dominating set consists of the center and one leaf. In either case all minimal total dominating sets are minimum. $\square$

