# Graffiti.pc #324: the two readings have opposite answers

Source: Ermelinda DeLaViña, [*Written on the Wall II*, Conjecture 324](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/), announced March 4, 2007. The printed catalogue (p. 190) puts a bar both on the graph and over its edge neighborhood. Search for `324` in the linked live catalogue. The results below do not assume that the author intended either formula over the other.

Work with a finite connected simple graph \(G\), with at least two vertices, and \(H=\overline G\). Use \(N_H(uv)=N_H(u)\cup N_H(v)\) for \(uv\in E(H)\), and let \(r\) be the Havel–Hakimi residue of \(G\). A total dominating set gives each vertex, including each selected vertex, a selected neighbor.

| Left side of the proposed bound by \(r+1\) | Result |
| --- | --- |
| \(\max_{uv\in E(H)}|V(G)\setminus N_H(uv)|\), the printed version | False. The five-vertex path is a counterexample. |
| \(\max_{uv\in E(H)}|N_H(uv)|\), with the outer bar removed | True. In fact every inclusion-minimal total dominating set has exactly two vertices. |

## Printed formula: a five-vertex counterexample

Let \(G=1-2-3-4-5\). For \(uv\in E(H)\), both endpoints lie in \(N_H(uv)\), and the vertices outside that neighborhood are precisely the common neighbors of \(u,v\) in \(G\). The maximum is \(1\), attained at \(u=1,v=3\). The sorted Havel–Hakimi degree lists are
\[
(2,2,2,1,1)\longrightarrow(1,1,1,1)
\longrightarrow(1,1,0)\longrightarrow(0,0),
\]
so \(r=2\). Thus \(1\le r+1\). The sets \(\{2,3,4\}\) and \(\{1,2,4,5\}\) totally dominate and are both inclusion-minimal: \(2,4\) are forced by the two leaves, and the other selected vertices in each set are needed to supply neighbors for \(2\) or \(4\). Their different cardinalities disprove the conclusion.

## Unbarred formula: proof for all finite graphs

Let \(G\) be a finite connected simple graph with at least two vertices and \(H=\overline G\). For an edge \(uv\) of \(H\), let \(N_H(uv)=N_H(u)\cup N_H(v)\) (including both endpoints). Let \(M=\max_{uv\in E(H)}|N_H(uv)|\), with empty maximum zero, and \(r=\operatorname{residue}(G)\). If \(M\le r+1\), then every minimal total dominating set of \(G\) consists of two vertices. This does not contradict the P5 disproof of the catalogue's printed outer-bar formula: here there is no outer complement.

### 1. What Havel–Hakimi does to the complement

On the complementary degree list, the Havel–Hakimi operation on \(G\) deletes a *smallest* entry \(d\), and subtracts one from the \(d\) *largest* remaining entries. Indeed, on a list of length \(s\), write complement degrees as \(s-1-a_i\). Removing a largest \(G\)-degree \(s-1-d\) and decrementing the corresponding largest \(s-1-d\) remaining \(G\)-degrees leaves those complement degrees unchanged, and decrements the other \(d\) degrees, which are the largest complementary ones. Ties are immaterial. The process ends with \(r\) entries each equal to \(r-1\).

Write \(D=\Delta(H)\). No degrees increase, so \(r\le D+1\). If \(D>0\), an edge incident to a vertex of degree \(D\) has union containing its \(D\) neighbors and itself, so \(M\ge D+1\). The hypothesis gives \(r\ge D\). The cases \(M\le3\) are immediate: \(H\) contains no simple path on four vertices, as the middle edge's neighborhood would contain all four vertices. Its components are \(K_1,K_2,P_3,K_3\). If \(D\le1\), it is a matching anyway.

Suppose \(D\ge2\) and \(r-1\ge2\). At each positive deletion the \(r\) eventual survivors have degrees at least \(r-1\). Since \(d\le D\le r\), every target degree is at least \(r-1\) and none becomes zero. Thus all isolates were present at the start and can be omitted from the analysis. If \(r=D+1\) then a positive deletion cannot lead, after removal of isolates, to the final list: reversing the last positive deletion would raise an entry of degree \(D\). So \(H\) consists of \(K_{D+1}\) and isolates. This also covers \(D=2,r=3\). For \(D=2,r=2\) we have \(M\le3\) as above. In the remaining case \(D\ge3,r=D\) and \(M=D+1\).

### 2. Reverse the reductions when \(r=D\ge3\)

Start at \(D\) vertices, all of degree \(D-1\). The first inverse operation for deletion size \(d\) raises \(d\) of them to degree \(D\) and adds a vertex of degree \(d\), where \(1\le d\le D\). Afterwards at least one current degree \(D\) is present and cannot be raised further. In any subsequent inverse operation, each incremented vertex must have current degree exactly \(D-1\): the forward operation had to target only degrees \(D\) before it could leave a degree \(D\) untouched. Thus existing degree-\(D-1\) entries provide the only places to spend inversions. Once an entry of degree at most \(D-2\) has been added, it can never be incremented, and every subsequently added entry also has degree at most \(D-2\), since the forward center is a minimum.

* If the first \(d\le D-2\) (or there are no inverse operations), the original positive-degree list has \(D\) high vertices \(Q\) of degrees \(D-1\) or \(D\), and low vertices whose degrees sum to \(s\), the number of increments on \(Q\). Then the sum of degrees in \(Q\) is \(D(D-1)+s\). Its internal degrees contribute at most \(D(D-1)\) and its cross edges at most \(s\), so equality forces \(Q\) to be a clique and every low stub to attach to it. Each high vertex has at most one low neighbor. If two distinct low vertices have neighbors in \(Q\), pick a distinct neighbor of each; their edge-neighborhood union includes all \(D\) vertices of \(Q\) and both low vertices, contradicting \(M=D+1\). Hence there is at most one nonisolated low vertex. The nontrivial component is a clique with at most one added vertex adjacent to a nonempty subset of that clique.
* If the first \(d=D\), we reach the all-\(D\) list of length \(D+1\); no more inversions are possible and the positive-degree part is \(K_{D+1}\).
* If the first \(d=D-1\), we reach \(D-1\) entries equal to \(D\) and two equal to \(D-1\). Further inverse deletions can have size at most two. For \(D\ge4\) all such new vertices are low. For \(D=3\) the only extra high possibility is an inverse deletion of size two, yielding \((3,3,3,3,2)\); after that the only possible extra operation has size one, yielding \((3,3,3,3,3,1)\). Neither list is realizable with \(M=4\). In fact, for a degree-three vertex \(v\), every neighbor \(u\) has \(N_H(u)\subseteq N_H[v]\) by the bound on the union, so \(N_H[v]\) is a component of order four. In either list all degree-three vertices must lie in one such component, as two require eight nonisolated vertices. Five degree-three vertices cannot fit; four make the component a \(K_4\) and leave a lone positive-degree vertex outside it, also impossible. We are therefore back to the low regime for all \(D\ge3\).

  For this last regime, the high set \(Q\) has size \(D+1\), with degree sum \(D(D+1)-2+s\) where \(s\le2\) is the total degree of the low vertices. The number of missing internal edges of \(Q\) is at most one, since the number of cross edges is at most \(s\). If \(Q\) is complete then its vertices have degree \(D\) within \(Q\) and there are no cross edges. This forces \(s=2\); the low vertices realize a single edge. If \(Q\) is missing one edge, the number of cross edges is exactly \(s\). No cross edge is possible: any high endpoint with a low neighbor is adjacent to a universal vertex of \(H[Q]\); the neighborhood union along that high-high edge already contains \(Q\), so the low neighbor violates the limit \(M=D+1\). Thus \(s=0\) and \(H[Q]\) is \(K_{D+1}\) minus one edge.

### 3. Total domination

In every listed case, the complement of each component of \(H\) has an isolated vertex. For the clique-plus-one case the added vertex had at least one neighbor in the clique (else it was an isolate), and that neighbor is isolated in the complement of the component. This also handles \(K_{D+1}\) minus one edge. Thus no total dominating set of \(G\) lies wholly in one \(H\)-component. Conversely any two vertices from distinct \(H\)-components are adjacent in \(G\) and total dominate \(G\). Every minimal total dominating set is therefore a pair, as claimed.

## Verification

The accompanying Lean archive includes two top-level results:

- `Graffiti324.disproof`: the negation of the printed statement, with the concrete path and residue checked.
- `Graffiti324.well_total_dominated_unbarred`: the unbarred statement for the ordinary positive Havel–Hakimi trace on the degree list of \(G\), ending with \(r\) zeros. It proves the stronger cardinality-two conclusion first. The translation from the original trace to the complementary sequence is also checked.

The unbarred theorem takes the usual terminating Havel–Hakimi trace as the witness of the residue; it does not reprove the general graphicality theorem that guarantees such traces for graphic lists. Both audited declarations use only `propext`, `Classical.choice`, and `Quot.sound`; there are no `sorry` or `native_decide` proofs.

