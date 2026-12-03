# Graffiti.pc Conjecture 367: strict and tied degree modes

[Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html), #367 (February 18, 2009), asks whether a tree with more than two vertices satisfies
\[
 \gamma_t(T)\ge \tfrac43\,dd(T)
\]
when its most frequent degree is two. Here \(dd(T)\) is the number of distinct vertex degrees. The collection's degree-mode definition also allows several degree values to tie. The distinction matters: **the bound holds if degree two occurs strictly more often than degree one, but fails if degree two need only be one of the modes.**

## Proof when degree two is the unique mode

Write \(n\) for the number of vertices, \(\ell\) for the number of leaves, \(n_2\) for the number of degree-two vertices, \(i=n-\ell\), and \(b\) for the number of distinct degrees at least three. Then \(dd(T)\le b+2\) and \(i\ge n_2+b\).

First keep track of parity in a total-domination bound. Let \(S\) be any total dominating set of size \(s\), \(Q=V(T)\setminus S\) of size \(q\), and \(o\) the number of nonleaves in \(Q\). There are at least \(q\) edges from \(Q\) to \(S\), since every vertex in \(Q\) has a neighbor in \(S\). If \(e_S\) is the number of edges in \(T[S]\), then \(2e_S\ge s\), since each vertex of \(S\) also has a neighbor in \(S\). The degree sum on \(S\) is therefore at least \(2e_S+q\), and the degree sum on \(Q\) is at least \(q+o\). Since the sum of all degrees is \(2(n-1)\) and \(n=s+q\), we get
\[
 o+2\le 2(s-e_S)\le 2\lfloor s/2\rfloor.
\]
There are at most \(s\) nonleaves in \(S\), so
\[
 i+2\le s+2\lfloor s/2\rfloor. \tag{1}
\]

Next use the tree degree identity
\[
 \ell=2+\sum_{\deg v\ge3}(\deg v-2).
\]
The sum is at least the sum of the \(b\) distinct positive excesses \(\deg v-2\). Compared with a contribution of 3 from each, only the excesses 1 and 2 can cause a shortfall, of at most 3 in total. Hence \(\ell\ge 3b-1\), and also \(\ell\ge2\).

Assume \(n_2>\ell\). If \(b=0,1,2\), then \(i\ge3,4,8\), respectively, by the preceding inequalities. Equation (1) forces \(s\ge3,4,6\), respectively, since its right side at \(s=2,3,5\) is \(4,5,9\). Each gives \(3s\ge4(b+2)\). If \(b\ge3\), then \(i\ge4b\), so (1) gives \(s\ge2b+1\) and \(3s\ge6b+3\ge4(b+2)\). Thus \(3s\ge4\,dd(T)\) for every total dominating set.

## Counterexamples when ties count

The four-vertex path has two vertices each of degrees 1 and 2. Its middle edge is a total dominating set of size 2, less than \(4dd(T)/3=8/3\).

There is also a 12-vertex example, above the collection's general small-graph screening threshold. Start with the path \(0,1,\dots,6\); attach two leaves to 0 and three to 6. It has five leaves, five vertices of degree two, one of degree three, and one of degree four. The set \(\{0,1,4,5,6\}\) totally dominates it. In fact (1) shows the total domination number is exactly 5, since it has seven nonleaves. This is less than \(4\cdot4/3\).

The written proof keeps the parity term in (1). Dropping that term would not settle the \(b=2\) case by the inequalities used here. The classical parity-free bound \(\gamma_t(T)\ge(n-\ell+2)/2\) was already known; no priority is claimed for that bound.
