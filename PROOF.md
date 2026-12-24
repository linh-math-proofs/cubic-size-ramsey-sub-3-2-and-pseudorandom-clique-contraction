# Partition universality at the optimal exponent k − k/Δ and size-Ramsey numbers of cubic graphs below n^(3/2)

- **Author:** Linh V. H. Le (`Unaffiliated, USA`, ORCID `0009-0009-4743-5806`)
- **Repository:** <https://github.com/linh-math-proofs/cubic-size-ramsey-sub-3-2-and-pseudorandom-clique-contraction>
- **Source problem:** arXiv:2612.15401
- **Zenodo DOI:** <https://doi.org/10.5281/zenodo.25538898>
- **Canonical files:** [`RESEARCH_NOTE.pdf`](RESEARCH_NOTE.pdf) · [`RESEARCH_NOTE.tex`](RESEARCH_NOTE.tex) · [`CITATION.cff`](CITATION.cff)

---
\title[Optimal partition universality via random cliques]{Partition universality at the optimal exponent $k-k/\Delta$ and size-Ramsey numbers of cubic graphs below $n^{3/2}$}
\author{Linh V. H. Le}
\address{Unaffiliated, USA}
\email{vhlinhle@gmail.com}
\date{\today}
\subjclass[2020]{05C55, 05D10, 05C80, 05C65}
\keywords{size-Ramsey numbers, partition universality, hypergraph containers, bounded-degree graphs, random hypergraphs}

## Abstract

Fix integers $k,\Delta,t\ge 2$. Extending our earlier random-clique result for $k\ge3$ to all $k\ge2$, we prove that for every $\varepsilon>0$ and every $n$ there is a $k$-uniform hypergraph on $O(n)$ vertices with $O(n^{k-k/\Delta+\varepsilon})$ edges such that in every $t$-colouring of its edges some colour class contains every $n$-vertex $k$-graph of maximum degree at most $\Delta$. A counting argument shows that the exponent $k-k/\Delta$ cannot be lowered, even without colours. For cubic graphs this gives $\hat r_t(H)\le n^{4/3+o(1)}$, improving the bound $n^{3/2+o(1)}$ of Dragani\'c and Petrova and of Campos, Dahia, Marciano and Mota; for every $\Delta\ge 4$ it improves the latter authors' exponent $2-2(\Delta-1)/(\Delta^2+\Delta-4)$ to $2-2/\Delta+o(1)$. The host is the $k$-shadow of a random family of large cliques. We absorb every dense piece of bounded order into one edge of an auxiliary padded uniform hypergraph, so that hypergraph containers, together with Ramsey's theorem inside each clique, control all colourings at once.

## Introduction

The size-Ramsey number $\hat r_t(H)$ of a graph $H$ is the least number of edges of a graph $G$ such that every $t$-colouring of $E(G)$ contains a monochromatic copy of $H$. For graphs $H$ on $n$ vertices with maximum degree $\Delta$, Kohayakawa, R\"odl, Schacht and Szemer\'edi~\cite{KRSS2011} proved $\hat r_t(H)\le n^{2-1/\Delta+o(1)}$, and, for $\Delta\ge4$, Allen and B\"ottcher~\cite{AB2022} improved this to $n^{2-1/(\Delta-1)+o(1)}$. For cubic graphs, the bound $\hat r_2(H)\le n^{8/5+o(1)}$ is due to Conlon, Nenadov and Truji\'c~\cite{CNT2022}, and Dragani\'c and Petrova~\cite{DP2025} proved $\hat r_2(H)\le n^{3/2+o(1)}$. Very recently, Campos, Dahia, Marciano and Mota~\cite[Theorem~1.1]{CDMM2026} replaced sparse regularity by hypergraph containers and proved, for all $\Delta\ge3$ and $t\ge2$,
\begin{equation}
  \hat r_t(H)\le C n^{2-\frac{2(\Delta-1)}{\Delta^2+\Delta-4}}(\log n)^3 ,
\end{equation}
which is again $n^{3/2}$ up to logarithms when $\Delta=3$. All these bounds come from *partition-universal* hosts, graphs whose every $t$-colouring has a colour class containing all $n$-vertex graphs of maximum degree $\Delta$. A universal graph must have $\Omega(n^{2-2/\Delta})$ edges by a counting argument~\cite{ACKRRS2000}, so for $\Delta=3$ there was a gap between $n^{4/3}$ and $n^{3/2}$. Without colours this exponent is attained: Alon and Capalbo~\cite{AC2008} constructed $(n,\Delta)$-universal graphs with $O(n^{2-2/\Delta})$ edges, and Nenadov~\cite{Nenadov2024} constructed $(n,\Delta)$-universal $k$-graphs with $n^{k-k/\Delta+o(1)}$ edges.

The obstruction at $n^{3/2}$ is local density. A host built from $G(N,p)$ must, by the $0$-statement of R\"odl and Ruci\'nski~\cite{RR1995}, have $p\gtrsim N^{-1/m_2(F)}$ for every fixed $F$ that $H$ may contain, so already a single copy of $K_4$ forces $p\gtrsim N^{-2/5}$ and hence $N^{8/5}$ edges; and since a non-regular graph such as $K_{\Delta+1}$ minus an edge can be attached to the rest of $H$ by a single edge, the components that can be removed before running containers are only the regular ones~\cite[Section~6]{CDMM2026}. Dragani\'c and Petrova~\cite{DP2025} and Campos, Dahia, Marciano and Mota therefore use hosts adapted to cliques, but the non-regular dense pieces still cost the exponent in~(eq:cdmm).

We close the gap in the exponent for every $\Delta$ and every uniformity. Write $k$-graph for a $k$-uniform hypergraph, $\hat r^{(k)}_t$ for the size-Ramsey number of $k$-graphs, and call a $k$-graph $G$ *$(n,\Delta,t)$-partition universal* if every $t$-colouring of $E(G)$ has a colour class containing a copy of every $k$-graph $H$ with $v(H)\le n$ and $\Delta(H)\le\Delta$.

**Theorem.** 
Fix integers $k,\Delta,t\ge2$ and $\varepsilon>0$. There are $C_0,C>0$ such that for every $n\ge1$ there is an $(n,\Delta,t)$-partition universal $k$-graph $G$ on $\lceil C_0n\rceil$ vertices with
\[
  e(G)\le Cn^{k-k/\Delta+\varepsilon}\qquad\text{and}\qquad \Delta(G)\le Cn^{k-1-k/\Delta+\varepsilon}.
\]
Consequently, $\min\{e(G): G \text{ is } (n,\Delta,t)\text{-partition universal}\}=n^{k-k/\Delta+o(1)}$, and every $n$-vertex $k$-graph $H$ with $\Delta(H)\le\Delta$ satisfies $\hat r^{(k)}_t(H)\le n^{k-k/\Delta+o(1)}$.

The matching lower bound is Proposition~(prop:lower). For $k\ge3$, Theorem~(thm:optimal) without the bound on $\Delta(G)$ was proved in~\cite[Theorem~1.5]{Le2026Hypergraph}; the new case is $k=2$, together with the maximum-degree bound for all $k$. Since uncoloured universal hosts at this exponent were already known~\cite{AC2008,Nenadov2024}, what is new at the exponent $k-k/\Delta$ is partition universality, and hence the size-Ramsey bound. For graphs, Theorem~(thm:optimal) gives the following.

**Corollary.** 
Fix $t\ge2$.

  
-  Every $n$-vertex graph $H$ with $\Delta(H)\le3$ satisfies $\hat r_t(H)\le n^{4/3+o(1)}$, and the least number of edges of an $(n,3,t)$-partition universal graph is $n^{4/3+o(1)}$. With an explicit logarithmic factor, there are $(n,3,t)$-partition universal graphs on $O_t(n)$ vertices with $O_t(n^{16/11}(\log n)^2)$ edges, already from Theorem~(thm:main) with $s=6$ (auxiliary uniformity $16$), and with $O_t(n^{10/7}(\log n)^2)$ edges. In particular $\hat r_t(H)\le n^{3/2-1/44}$ for all large $n$.
  
- For every $\Delta\ge4$, every $n$-vertex graph $H$ with $\Delta(H)\le\Delta$ satisfies $\hat r_t(H)\le n^{2-2/\Delta+o(1)}$. This improves the exponent in~(eq:cdmm) by $\frac{4(\Delta-2)}{\Delta(\Delta^2+\Delta-4)}$.

For $3$-graphs of maximum degree $4$, Theorem~(thm:optimal) recovers the bound $\hat r^{(3)}_t(H)\le n^{9/4+o(1)}$ of~\cite[Theorem~1.5]{Le2026Hypergraph}. Remark~(rem:nr) explains in what sense these bounds go below the exponent dictated by non-regular dense pieces, for every $(k,\Delta)\ne(2,2)$.

### The host and the general theorem

For integers $N\ge q\ge k$ and $\tilde p\in[0,1]$, let $\cA\subseteq\binom{[N]}{q}$ contain each $q$-subset of $[N]$ independently with probability $\tilde p$, and let
\[
  \Gcl(N,q,\tilde p):=\Bigl([N],\ \bigcup_{Q\in\cA}\tbinom{Q}{k}\Bigr)
\]
be the union of the complete $k$-graphs on the chosen $q$-sets. Theorem~(thm:optimal) follows from a single statement about this host that depends on the density of $H$ only at large scales. For a $k$-graph $H$, put
\[
  \mk(H):=\max\Bigl\{\frac{e(J)-1}{v(J)-k}: J\subseteq H,\ e(J)\ge2\Bigr\},
\]
and, for an integer $s\ge k$, define the *connected tail density*
\[
  \mtail(H):=\max\Bigl\{\frac{e(J)-1}{v(J)-k}: J\subseteq H \text{ connected},\ v(J)>s,\ e(J)\ge2\Bigr\},
\]
with $\max\emptyset:=0$. Here connectivity refers to the $2$-section $2(H)$, the graph on $V(H)$ joining two vertices that lie in a common edge. Call $G$ *$(n,\Delta,{>*s,\theta,t)$-partition universal} if every $t$-colouring of $E(G)$ has a colour class containing every $k$-graph $H$ with $v(H)\le n$, $\Delta(H)\le\Delta$ and $\mtail(H)\le\theta$. Finally, with $e_+(H):=\max(1,e(H))$, let
\[
  L(N,H):=\min\bigl(e_+(H),\ (\ln N)\ln(e\cdot e_+(H))\bigr),\qquad L(N,n):=\min\bigl(n,\ (\ln N)\ln(en)\bigr),
\]
and write $R^{(k)}_t(r)$ for the $t$-colour Ramsey number of the complete $k$-graph $K^{(k)}_r$.

**Theorem.** 
Fix integers $k,\Delta,t\ge2$, an integer $s\ge k+1$ and a real $\theta>\frac1{k-1}$. Put $r_0:=(s-1)\Delta+1$ and $q:=R^{(k)}_t(r_0)$. There are $C_0,C'\ge10$ such that the following holds for all integers $n\ge1$ and $N\ge C_0n$ and every $\tilde p\in(0,1]$ with
\[
  \tilde p\ \ge\ \min\Bigl(1,\ C'N^{k-1/\theta}L(N,n)\Big/\tbinom{N}{q}\Bigr).
\]
Let $\mu:=\binom Nq\tilde p$ and $G\sim\Gcl(N,q,\tilde p)$.

  
-  With probability at least $1-2e^{-\mu/4}\ge1-2e^{-2N}$, we have $e(G)\le2\binom qk\mu$ and $G$ is $(n,\Delta,{>}s,\theta,t)$-partition universal.
  
-  With probability at least $1-2e^{-\mu/4}-Ne^{-q\mu/(3N)}\ge\frac12$, in addition
  \[
    \Delta(G)\le2q\tbinom{q-1}{k-1}\mu/N.
  \]

In particular, for every $n\ge1$ there is an $(n,\Delta,{>}s,\theta,t)$-partition universal $k$-graph on $\lceil C_0n\rceil$ vertices with
\[
  e(G)\le Cn^{k-1/\theta}(\ln(en))^2\qquad\text{and}\qquad\Delta(G)\le Cn^{k-1-1/\theta}(\ln(en))^2,
\]
where $C$ depends only on $k,\Delta,t,s,\theta$.

The point of the tail density is that it is small for every bounded-degree $k$-graph once $s$ is large: a connected $J$ with $\Delta(J)\le\Delta$ and $v(J)>s$ has $e(J)\le\Delta v(J)/k$, so $\mtail(H)\le\frac\Delta k+\frac{\Delta-1}{s+1-k}$. Dense pieces of $H$, such as copies of $K_4$ in a cubic graph, enter only through blocks of order at most $s$, and Theorem~(thm:main) charges nothing for them. For instance, if every component of $H$ has at most $s$ vertices, then $\mtail(H)=0$ and Theorem~(thm:main) gives hosts with $n^{1+o(1)}$ edges.

### Architecture of the proof

The proof has three components. *The lift* (Lemma~(lem:lift)) replaces $H$ by an $r_0$-uniform, $r_0$-partite hypergraph $H^{(r_0)}$: it merges blocks of edges of $H$ whenever the $\theta$-excess $(|E|-1)-\theta(|V|-k)$ of their union exceeds the sum of their own excesses, which keeps blocks connected and of order at most $s$, and it pads each block with fresh dummy vertices to an $r_0$-set. Merging stops when no family of blocks violates the padded density bound $m_{(r_0)}(H^{(r_0)})\le\theta^{(r_0)}:=((r_0-k)+1/\theta)^{-1}$, and the container exponent $r_0-1/\theta^{(r_0)}$ attached to this bound equals $k-1/\theta$. *The containers* (Theorem~(thm:containers), imported from~\cite{Le2026Hypergraph}) are built for the single-edge pattern $K^{(r_0)}_{r_0}$, so a container is small precisely when it has few edges. *The host* (Section~(sec:host)) supplies the edges of the auxiliary $r_0$-graph: by Ramsey's theorem each chosen $q$-clique contains an $r_0$-set whose $k$-shadow is monochromatic, so a bad colouring yields, for every colour, an $H^{(r_0)}$-free $r_0$-graph. Its fingerprints are few and its containers meet at most a quarter of all $q$-sets, and a union bound over fingerprints finishes the proof.

### Why this design

Several simpler choices fail or break the argument: the first shapes the lift, the others the host. First, padding each edge of $H$ separately would make the auxiliary density of a padded $K_4$ equal to $5/(5r_0-8)$, so the container exponent would be $r_0-(5r_0-8)/5=8/5$, no better than $m_2(K_4)=5/2$ allows. Merging is what moves dense pieces out of the threshold, and it has to be generic rather than gadget-specific. A gadget rule that contracts only triangle clusters fails: in $K_4$ with one edge subdivided ($K_4-e$ plus a vertex joined to the two vertices of degree $2$ of $K_4-e$; $5$ vertices and $7$ edges), contracting the diamond $K_4-e$ into one block on $4$ vertices still leaves three blocks (the $4$-vertex diamond and the two edges incident to the subdividing vertex) on $5$ vertices with lifted $r_0$-density $m_{(r_0)}=(3-1)/((5+(r_0-4)+2(r_0-2))-r_0)=2/(2r_0-3)$ (corresponding to incremental density $(3-1)/((5-2)-(4-2))=2$), which would give container exponent $r_0-(2r_0-3)/2=3/2$. Triangle-free subcubic graphs such as $K_{3,3}-e$, with $m_2(K_{3,3}-e)=7/4$, offer no triangle to contract at all.

Second, the proof needs the host to range over *all* $q$-subsets of $[N]$, because Theorem~(thm:containers) is applied to arbitrary $H^{(r_0)}$-free $r_0$-graphs on $[N]$ and the containers must meet only a quarter of all $q$-sets. For a fixed edge-disjoint family of cliques this step breaks. There are algebraic (modular-sum Steiner) packings, such as $\{x\in(\mathbb Z/M)^4:\sum_jx_j\equiv0\}$ for $k=3$, with a subfamily of cliques of positive density that contains no copy of a fixed bounded-degree configuration in which some dense block has more than $k$ interface vertices, that is, vertices lying in edges outside the block: any $k$ vertices of such a block fix the packing clique containing them, and a modular constraint forces that clique to lie outside the subfamily.

Blow-ups fail as well. Let $G_0$ be a sparse $k$-graph on $N/q$ vertices admitting a $(t-1)$-colouring without monochromatic $K^{(k)}_{k+1}$, such as $G^{(k)}(N/q,p)$ below the Ramsey threshold of $K^{(k)}_{k+1}$, and add a complete $k$-graph inside each part of the blow-up $G_0[q]$. For $t\ge3$ and $\Delta\ge k$ (in particular for all graphs with $\Delta\ge2$), colour $1$ takes all these internal cliques, whose components have only $q$ vertices, while colours $2,\dots,t$ lift the colouring of $G_0$, so no colour contains the $k$-graph formed by a copy of $K^{(k)}_{k+1}$ and a disjoint loose path on more than $q$ vertices, whose maximum degree is $k\le\Delta$. Finally, the clique size $q$ must grow with $\varepsilon$: Proposition~(prop:fixedq) shows that for every fixed $q$ the host $\Gcl(N,q,\tilde p)$ misses the exponent $k-k/\Delta$ by a positive amount.

### External inputs

Besides Ramsey's theorem and Chernoff bounds, we use the container theorem of our companion paper~\cite[Theorem~1.1]{Le2026Hypergraph}, whose proof rests on the strong hypergraph regularity lemma of R\"odl and Schacht~\cite[Theorem~17]{RS2007}, the counting and extension lemmas for regular complexes of Cooley, Fountoulakis, K\"uhn and Osthus~\cite[Section~4]{CFKO2009}, and the container lemma of Campos and Cheng~\cite[Theorems~1.1 and~A.1]{CC2026}.

### Companion paper and shared material

This note builds on our companion paper~\cite{Le2026Hypergraph}, which proves, for every $k\ge3$ and via the same random $q$-clique host and dense-block lift, that there are $(n,\Delta,t)$-partition-universal $k$-graphs with $O_\varepsilon(n^{k-k/\Delta+\varepsilon})$ edges and $\hat r^{(k)}_t(H)\le n^{k-k/\Delta+o(1)}$~\cite[Theorem~1.5]{Le2026Hypergraph}. We import from it, without change, the container theorem (Theorem~(thm:containers), which is~\cite[Theorem~1.1]{Le2026Hypergraph} together with its supporting~\cite[Proposition~2.1, Theorem~2.2 and Lemma~3.1]{Le2026Hypergraph}) and the colouring and fingerprint union-bound argument in the proof of Theorem~(thm:main) (from the proof of~\cite[Theorem~1.5(a)]{Le2026Hypergraph}). The lift (Lemma~(lem:lift)) adapts~\cite[Lemma~5.2]{Le2026Hypergraph}, and the extremal-density facts in Remark~(rem:nr) are from~\cite[Theorem~1.4 and Lemma~5.1]{Le2026Hypergraph}. What is new here is the graph case $k=2$ (Corollary~(cor:cubic)); the connected tail-density generalisation of Theorem~(thm:main) to all $\theta>\frac1{k-1}$, with minimum-cardinality connected merging in Lemma~(lem:lift); the maximum-degree bound of Theorem~(thm:main)(main:b); the strict gap $\tnr(k,\Delta)>\frac\Delta k$ in Remark~(rem:nr); and Proposition~(prop:fixedq). For a complementary $1$-density spanning universality result in random graphs, see~\cite{Le2026OneDensity}.

## The lift

For an $r$-graph $\cM$ on $[N]$, write $\partial_k\cM:=([N],\bigcup_{W\in E(\cM)}\binom Wk)$ for its $k$-shadow. For an $r$-graph $F$, the blow-up $F[n]$ has vertex set $V(F)\times[n]$ and an edge $\{(u_1,a_1),\dots,(u_r,a_r)\}$ for each $\{u_1,\dots,u_r\}\in E(F)$ and $a_1,\dots,a_r\in[n]$. Thus $H\subseteq K^{(r)}_r[n]$ means that $H$ is $r$-partite with parts of size at most $n$.

The uniformity $r_0:=(s-1)\Delta+1$ is chosen so that a greedy colouring makes every block rainbow, and padding then lands in the single-edge blow-up $K^{(r_0)}_{r_0}[n_{r_0}]$ (Figure~(fig:lift)).

\begin{figure}[ht]
\centering
\begin{tikzpicture}[x=0.9cm,y=0.9cm,every node/.style={font=\small}]
  \draw (0,0)--(1,0.6)--(2,0)--(1,-0.6)--(0,0) (1,0.6)--(1,-0.6) (0,0)--(-1.5,0);
  \foreach \x/\y in {0/0,1/0.6,1/-0.6,2/0,-1.5/0}{\fill (\x,\y) circle (1.6pt);}
  \node[above left] at (-0.8,0.05) {\footnotesize other block};
  \draw[blue!60!black,rounded corners=8pt,thick] (-0.35,-0.9) rectangle (2.35,0.9);
  \node[blue!60!black,anchor=west] at (-0.35,1.2) {block $V_j$, $|V_j|\le s$};
  \foreach \x in {3.0,3.45,3.9,4.35}{\draw[fill=white] (\x,0) circle (1.6pt);}
  \node at (3.55,0.45) {dummies $D_j$};
  \draw[green!40!black,rounded corners=10pt,thick,dashed] (-0.6,-1.15) rectangle (4.95,1.55);
  \node[green!40!black] at (2.1,-1.5) {edge $f_j=V_j\sqcup D_j$ of $H^{(r_0)}$};
\end{tikzpicture}
\caption{The lift. A merged block of $H$ is padded with fresh dummy vertices to an $r_0$-set; blocks meet in at most $k-1$ vertices.}
\end{figure}

**Lemma.** 
Fix integers $k,\Delta\ge2$, $s\ge k+1$ and a real $\theta>\frac1{k-1}$, and put
\[
  r_0:=(s-1)\Delta+1\ge5,\qquad \theta^{(r_0)}:=\Bigl((r_0-k)+\frac1\theta\Bigr)^{-1}.
\]
Then $\theta^{(r_0)}>\frac1{r_0-1}$ and $r_0-1/\theta^{(r_0)}=k-1/\theta>1$. Moreover, for every $n\ge1$ and every $k$-graph $H$ on $[n]$ with $e(H)\ge1$, $\Delta(H)\le\Delta$ and $\mtail(H)\le\theta$, there is an $r_0$-graph $H^{(r_0)}$ on a vertex set containing $[n]$ such that:

  
-  $1\le e(H^{(r_0)})\le e(H)$, $\Delta(H^{(r_0)})\le\Delta$, $v(H^{(r_0)})\le n_{r_0}$, and $H^{(r_0)}\subseteq K^{(r_0)}_{r_0}[n_{r_0}]$ with $n_{r_0}:=\bigl\lceil(1+(r_0-k)\Delta/k)n\bigr\rceil$;
  
-  $m_{(r_0)}(H^{(r_0)})\le\theta^{(r_0)}$;
  
-  for every $r_0$-graph $\cM$ on $[N]$ and every injective homomorphism $\phi\colon H^{(r_0)}\to\cM$, the restriction $\phi|_{[n]}$ is an injective homomorphism $H\to\partial_k\cM$.

Choosing a union of *minimum* cardinality keeps every block connected, and connectivity is what lets the tail density bound the block size by $s$.

**Proof.** 
Since $0<1/\theta<k-1$, we get $(r_0-k)+1/\theta<r_0-1$, which gives both numerical claims. Also $r_0-s=(s-1)(\Delta-1)\ge2$.

*Merging.* Start with the list of blocks $B_j=(V_j,E_j)$, one for each edge $e\in E(H)$, with $V_j=e$ and $E_j=\{e\}$. We maintain four invariants: (i) the sets $E_j$ partition $E(H)$ and $V_j=\bigcup E_j$; (ii) each $B_j$ is connected; (iii) $|E_j|-1\ge\theta(|V_j|-k)$; (iv) $|V_j|\le s$. They hold initially. For an index set $I$ write $U_I:=\bigcup_{j\in I}V_j$ and $E_I:=\bigsqcup_{j\in I}E_j$. While some $I$ with $|I|\ge2$ satisfies
\begin{equation}
  |I|-1>\theta\Bigl(|U_I|-k-\sum_{j\in I}(|V_j|-k)\Bigr),
\end{equation}
choose such an $I$ of minimum cardinality (lexicographically first among these), and replace the blocks $B_j$, $j\in I$, by $B_I:=(U_I,E_I)$. Invariant (i) is immediate.

*Connectivity.* Suppose $B_I$ is disconnected. Since each $B_j$ is connected, $I=I_1\sqcup I_2$ with $I_1,I_2\neq\emptyset$ and $U_{I_1}\cap U_{I_2}=\emptyset$. By minimality, (eq:merge) fails for $I_1$ and $I_2$ (trivially if $|I_a|=1$). Adding the two failures and using $1<\theta k$ gives
\[
  |I|-1=(|I_1|-1)+(|I_2|-1)+1<\theta\Bigl(|U_{I_1}|+|U_{I_2}|-2k-\sum_{j\in I}(|V_j|-k)\Bigr)+\theta k,
\]
and the right-hand side equals $\theta(|U_I|-k-\sum_{j\in I}(|V_j|-k))$, contradicting~(eq:merge). So (ii) holds.

*Density and size.* Summing (iii) over $j\in I$ and adding~(eq:merge) gives $|E_I|-1>\theta(|U_I|-k)$, so (iii) holds strictly for $B_I$. As $B_I$ is a connected subgraph of $H$ with $|E_I|\ge2$ and density above $\theta\ge\mtail(H)$, we must have $|U_I|\le s$, which is (iv). Each merge shortens the list, so the procedure stops at blocks $B_1,\dots,B_m$ for which~(eq:merge) fails for every $I$ with $|I|\ge2$. For $I=\{i,j\}$ this failure reads $1\le\theta(k-|V_i\cap V_j|)$, so $|V_i\cap V_j|\le k-1$ and in particular $V_i\neq V_j$.

*Padding.* Let $G_{\mathrm{blk}}$ be the graph on $[n]$ joining $u,v$ whenever $\{u,v\}\subseteq V_j$ for some $j$. A vertex $u$ lies in at most $\deg_H(u)\le\Delta$ blocks, each with at most $s-1$ other vertices, so $\Delta(G_{\mathrm{blk}})\le(s-1)\Delta=r_0-1$, and a greedy proper colouring $\chi_0\colon[n]\to[r_0]$ of $G_{\mathrm{blk}}$ is injective on every $V_j$. Take pairwise disjoint sets $D_1,\dots,D_m$ of new vertices with $|D_j|=r_0-|V_j|\ge r_0-s>0$, extend $\chi_0$ to map each $D_j$ bijectively onto $[r_0]\setminus\chi_0(V_j)$, and let $H^{(r_0)}$ have edges $f_j:=V_j\sqcup D_j$ for $j\in[m]$.

The edges $f_j$ are distinct because the $D_j$ are disjoint and nonempty. Since $m\le e(H)\le\Delta n/k$ and $|V_j|\ge k$, we get $v(H^{(r_0)})\le n+m(r_0-k)\le n_{r_0}$. Vertices of $[n]$ keep degree at most $\deg_H$ and dummy vertices have degree~$1$. Every edge receives all $r_0$ colours of $\chi_0$, so $H^{(r_0)}\subseteq K^{(r_0)}_{r_0}[n_{r_0}]$. This proves~(lift:a).

For~(lift:b), let $J\subseteq H^{(r_0)}$ have $e(J)\ge2$, and let $I$ index its edges. Since $J$ contains $U_I$ and all $D_j$ with $j\in I$, and~(eq:merge) fails for $I$,
\[
  v(J)-r_0\ \ge\ (|I|-1)(r_0-k)+\Bigl(|U_I|-k-\sum_{j\in I}(|V_j|-k)\Bigr)\ \ge\ (|I|-1)\Bigl((r_0-k)+\frac1\theta\Bigr)=\frac{e(J)-1}{\theta^{(r_0)}}.
\]
For~(lift:c), every $e\in E(H)$ lies in some $E_j$, hence $e\subseteq f_j$ and $\phi(e)\in\binom{\phi(f_j)}k\subseteq E(\partial_k\cM)$.

## Containers for the lifted hypergraph

We import the container theorem of the companion paper, specialised to the single-edge pattern. Recall $m_{(r)}$ and $L(N,H)$ from Section~(sec:intro-host).

**Theorem ({\cite[Theorem~1.1 with $k:=r$ and $F:=K^{(r)}_r$).** {Le2026Hypergraph}}]
Fix $r\ge3$, $\Delta\ge2$ and $\alpha\in(0,1)$. There is $C=C(r,\Delta,\alpha)\ge8$ such that for every real $\theta\ge\frac1{r-1}$, all $n\ge1$ and $N\ge Cn$, and every $H\subseteq K^{(r)}_r[n]$ with $v(H)\le n$, $\Delta(H)\le\Delta$ and $m_{(r)}(H)\le\theta$, there are a family $\cS\subseteq2^{E(K^{(r)}_N)}$ and $r$-graphs $X_S$ on $[N]$, $S\in\cS$, such that:

  
-  $|S|\le CN^{r-1/\theta}L(N,H)$ for every $S\in\cS$;
  
-  for every $H$-free $r$-graph $G$ on $[N]$ there is $S\in\cS$ with $S\subseteq E(G)\subseteq E(X_S)$;
  
-  $e(X_S)\le\alpha\binom Nr$ for every $S\in\cS$.

The standing hypotheses hold where we use the theorem: we take $r=r_0\ge5\ge3$ and $H=H^{(r_0)}$, which lies in $K^{(r_0)}_{r_0}[n_{r_0}]$ and has $m_{(r_0)}(H^{(r_0)})\le\theta^{(r_0)}$ with $\theta^{(r_0)}>\frac1{r_0-1}$ by Lemma~(lem:lift); and since the only $K^{(r)}_r$-free $r$-graph is the empty one, the conclusion of~\cite{Le2026Hypergraph} that $X_S$ is $\alpha\binom Nr$-close to $K^{(r)}_r$-free is exactly~(cont:c). Its proof embeds $H$ into every dense $r$-graph while avoiding a sparse family of partial copies, by R\"odl--Schacht regularity and the CFKO counting and extension lemmas~\cite[Proposition~2.1 and Theorem~2.2]{Le2026Hypergraph}, and feeds this supersaturation, via a cover-weight lemma~\cite[Lemma~3.1]{Le2026Hypergraph}, to the Campos--Cheng container lemma.

## Clique percolation: proof of Theorem~(thm:main
)

**Proof (Proof of Theorem~(thm:main)).** 
Let $r_0$ and $\theta^{(r_0)}$ be as in Lemma~(lem:lift), $\gamma:=k-1-1/\theta>0$ and $q=R^{(k)}_t(r_0)\ge5$. Write $Q_{r_0}:=\binom q{r_0}$, $Q_k:=\binom qk$, $Q_{k-1}:=\binom{q-1}{k-1}$, set $\alpha:=1/(4tQ_{r_0})$, and let $\Lambda:=\lceil2+(r_0-k)\Delta/k\rceil$, so that $n_{r_0}\le\Lambda n$. Let $C_1:=C(r_0,\Delta,\alpha)$ be the constant of Theorem~(thm:containers), $C_2:=(1+\Delta)C_1$, choose $\beta\in(0,1)$ with $\beta\ln(e^22^tQ_{r_0}/\beta)\le\frac14$, and set
\[
  C_0:=\max(C_1\Lambda,\ 2q,\ 10,\ 2t\Delta),\qquad C':=\max\Bigl(\frac{tC_2}\beta,\ 8t\Delta,\ \frac{12}\gamma,\ 10\Bigr).
\]
Fix $n$, $N\ge C_0n$ and $\tilde p$ as in the statement, write $M_q:=\binom Nq$ and $\mu_1:=\frac qN\mu=\binom{N-1}{q-1}\tilde p$.

*Edges and degrees.* First, $\mu\ge8N$ and $\mu_1/3\ge\ln(4N)$. Indeed, if $\tilde p<1$ then $\mu\ge C'N^{1+\gamma}$ and $\mu_1/3\ge\frac{5C'}3N^\gamma\ge\frac{20}\gamma N^\gamma>20\ln N$; if $\tilde p=1$ then $N\ge2q\ge10$ gives $\mu\ge\binom N5>25N$ and $\mu_1/3\ge\frac13\binom{N-1}4>N$. A vertex lies in $D(v)\sim\mathrm{Bin}(\binom{N-1}{q-1},\tilde p)$ chosen cliques, each contributing $Q_{k-1}$ edges at $v$, and $e(G)\le Q_k|\cA|$. For $\tilde p\ge\frac12$ the bounds $e(G)\le2Q_k\mu$ and $\Delta(G)\le2Q_{k-1}\mu_1$ hold deterministically. For $\tilde p<\frac12$, Chernoff's bound gives $\Pr(|\cA|>2\mu)\le e^{-\mu/3}$ and the probability that $D(v)>2\mu_1$ for some $v$ is at most $Ne^{-\mu_1/3}\le\frac14$.

*Reduction to lifted hypergraphs.* If $n<k$ there is nothing to prove, so let $n\ge k$. Padding with isolated vertices, it suffices to embed every $H$ in the family $\cF^*$ of $k$-graphs on $[n]$ with $e(H)\ge1$, $\Delta(H)\le\Delta$ and $\mtail(H)\le\theta$. Since each member has at most $\Delta n/k$ edges and $\binom nk\le n^k-1$,
\[
  |\cF^*|\le\Bigl(\tbinom nk+1\Bigr)^{\Delta n/k}\le n^{\Delta n}=e^{\Delta n\ln n}.
\]

For $H\in\cF^*$, Lemma~(lem:lift) gives $H^{(r_0)}\subseteq K^{(r_0)}_{r_0}[n_{r_0}]$ with $v(H^{(r_0)})\le n_{r_0}\le N/C_1$, $1\le e(H^{(r_0)})<\Delta n$ (so $L(N,H^{(r_0)})\le(1+\Delta)L(N,n)$), $\Delta(H^{(r_0)})\le\Delta$ and $m_{(r_0)}(H^{(r_0)})\le\theta^{(r_0)}$. Theorem~(thm:containers) at uniformity $r_0$, together with $r_0-1/\theta^{(r_0)}=k-1/\theta$, gives a deterministic fingerprint family $\cS_H$ with
\[
  |S|\le C_2N^{k-1/\theta}L(N,n)\quad(S\in\cS_H)
\]
and containers $X_{H,S}$ with $e(X_{H,S})\le\alpha\binom N{r_0}$.

*Colourings.* The remaining argument is the one in the proof of~\cite[Theorem~1.5(a)]{Le2026Hypergraph}, verbatim, with Lemma~(lem:lift) in place of~\cite[Lemma~5.2]{Le2026Hypergraph} and the bounds above substituted. Ramsey's theorem inside each chosen clique and Lemma~(lem:lift)(lift:c) turn a colouring in which each colour class misses some member of $\cF^*$ into $H^{(r_0)}$-free $r_0$-graphs; by the choice of $\alpha$ their containers meet at most $\frac14M_q$ $q$-sets, and a union bound over fingerprints of at most $m_{\mathrm{fp}}:=\lfloor tC_2N^{k-1/\theta}L(N,n)\rfloor$ chosen cliques and over $(H_1,\dots,H_t)\in(\cF^*)^t$ bounds the probability of a bad colouring by $e^{t\Delta n\ln n+\mu/4-3\mu/4}$.

The uniformity $k\ge3$ enters that argument only through lower bounds on $\mu$: namely $\mu\ge8N$, which we verified above for all $k\ge2$; $m_{\mathrm{fp}}\le\beta\mu$, which follows from $C'\ge tC_2/\beta$ when $\tilde p<1$ (when $\tilde p=1$ no bad colouring exists, as $\cA$ consists of all $q$-sets); and
\begin{equation}
  t\Delta n\ln n\le\tfrac{t\Delta}2NL(N,n)\le\tfrac\mu{16}.
\end{equation}
The first inequality in~(eq:mu-entropy) is trivial for $n=1$, and for $n\ge2$ it follows from $N\ge8n$ and $\ln N>2$ for either value of $L(N,n)$; the second uses $k-1/\theta>1$ and $C'\ge8t\Delta$. Hence a bad colouring has probability at most $e^{-\mu/4}$. Together with the edge bound this proves~(main:a), and subtracting the degree failure probability proves~(main:b), as $1-2e^{-20}-\frac14>\frac12$.

Finally take $N:=\lceil C_0n\rceil$ and
\[
  \tilde p:=\min\bigl(1,\ C'N^{k-1/\theta}L(N,n)/M_q\bigr),
\]
so that $\mu\le C'N^{k-1/\theta}L(N,n)$, and fix an outcome satisfying~(main:b).

## Densities, the optimal exponent, and the lower bound

**Proof (Proof of Theorem~(thm:optimal)).** 
Given $\varepsilon\in(0,1)$, let $1/\theta:=\max(\frac k\Delta-\frac\varepsilon2,\frac k{2\Delta})$, so that $\theta>\frac\Delta k\ge\frac1{k-1}$ and $k-1/\theta\le k-k/\Delta+\varepsilon/2$. Choose $s\ge k+1$ with $\frac{\Delta-1}{s+1-k}\le\theta-\frac\Delta k$. Let $H$ have maximum degree at most $\Delta$. A connected $J\subseteq H$ on $v>s$ vertices has $e(J)\le\lfloor\Delta v/k\rfloor$, and $(\Delta v/k-1)/(v-k)=\Delta/k+(\Delta-1)/(v-k)$ decreases in $v$, so
\[
  \mtail(H)\le\max_{v>s}\frac{\lfloor\Delta v/k\rfloor-1}{v-k}\le\frac\Delta k+\frac{\Delta-1}{s+1-k}\le\theta .
\]
Hence the two notions of partition universality, with and without the tail-density condition, coincide here, and Theorem~(thm:main) gives the stated host, the factor $(\ln(en))^2$ being absorbed by $n^{\varepsilon/2}$.

To obtain one sequence, write $G_{n,\varepsilon}$ for this host and $C_{0,\varepsilon},C_\varepsilon$ for its constants. Let $m(n)$ be the largest $m\le n$ with $\max(2C_{0,1/m},C_{1/m})\le n^{1/m}$, or $m(n)=1$ if there is none; then $m(n)\to\infty$, and we take $G_n:=G_{n,1/m(n)}$. Then $v(G_n)=n^{1+o(1)}$ and $e(G_n)=n^{k-k/\Delta+o(1)}$, and Proposition~(prop:lower) gives the matching lower bound.

**Proof (Proof of Corollary~(cor:cubic)).** 
Part~(a) except the explicit bound, and part~(b), are Theorem~(thm:optimal) with $k=2$; the gain in~(b) is the identity $\frac2\Delta-\frac{2(\Delta-1)}{\Delta^2+\Delta-4}=\frac{4(\Delta-2)}{\Delta(\Delta^2+\Delta-4)}$. For the explicit bounds, let $H$ satisfy $\Delta(H)\le3$. A connected subgraph of $H$ on $v$ vertices has at most $\lfloor3v/2\rfloor$ edges, so
\begin{equation}
  \mtail(H)\le\max_{v>s}\frac{\lfloor3v/2\rfloor-1}{v-2}.
\end{equation}
The ratio in~(eq:cubic-tail) equals $\frac95$, $\frac{11}6$, $\frac{12}7$ and $\frac74$ at $v=7,8,9,10$, and is at most $\frac32+\frac2{v-2}\le\frac{31}{18}$ for $v\ge11$. Hence $\mtail(H)\le\frac{11}6$ for $s=6$ and $\mtail(H)\le\frac74$ for $s=8$.

Theorem~(thm:main) with $k=2$, $\Delta=3$ and $(s,\theta)=(6,\frac{11}6)$, so that $r_0=16$, gives hosts with $O_t(n^{2-6/11}(\ln(en))^2)=O_t(n^{16/11}(\log n)^2)$ edges; since $\frac{16}{11}=\frac{64}{44}<\frac32-\frac1{44}$, this yields $\hat r_t(H)\le n^{3/2-1/44}$ for all large $n$. With $(s,\theta)=(8,\frac74)$ we obtain $O_t(n^{2-4/7}(\ln(en))^2)=O_t(n^{10/7}(\log n)^2)$ edges.

**Remark.** 
Put
\[
  \tnr(k,\Delta):=\max\Bigl\{\frac{e(J)-1}{v(J)-k}:\ J\text{ a }k\text{-graph, not }\Delta\text{-regular},\ \Delta(J)\le\Delta,\ e(J)\ge2\Bigr\}.
\]
Dense non-regular pieces cannot be removed before running containers~\cite[Section~6]{CDMM2026}. By~\cite[Theorem~1.4]{Le2026Hypergraph}, $\tnr(2,\Delta)=\frac{\Delta^2+\Delta-4}{2(\Delta-1)}$, attained by $K_{\Delta+1}$ minus an edge, so the exponent in~(eq:cdmm) is exactly $2-1/\tnr(2,\Delta)$. The new point is the strict inequality $\tnr(k,\Delta)>\frac\Delta k$ for every $(k,\Delta)\neq(2,2)$, so that Theorem~(thm:optimal) improves on $k-1/\tnr(k,\Delta)$ by the positive amount $\frac k\Delta-\frac1{\tnr(k,\Delta)}$.

For $\Delta=2$ and $k\ge3$, two $k$-edges sharing $k-1$ vertices give $\tnr\ge1>\frac2k$. For $\Delta\ge3$, let $v:=k(\Delta+1)$ and $e^*:=\Delta(\Delta+1)-1$, so $e^*<\Delta v/k$ and $e^*\le\binom vk$. By the degree-variance swap of~\cite[Lemma~5.1]{Le2026Hypergraph}, a $k$-graph on $[v]$ with $e^*$ edges minimising $\sum_u\deg(u)^2$ has all degrees in $\{\Delta-1,\Delta\}$, and it is not $\Delta$-regular since $ke^*<\Delta v$. Hence $\tnr(k,\Delta)\ge\frac{e^*-1}{v-k}=\frac\Delta k+\frac{\Delta-2}{k\Delta}$.

**Proposition ({\cite{ACKRRS2000,Nenadov2024}}).** 
For all $k,\Delta\ge2$ there is $c_{k,\Delta}>0$ such that for every $n\ge k$, every $k$-graph $G$ containing a copy of every $k$-graph $H$ with $v(H)\le n$ and $\Delta(H)\le\Delta$ satisfies $e(G)\ge c_{k,\Delta}n^{k-k/\Delta}$. If moreover $v(G)\le C_0n$, then $\Delta(G)\ge(kc_{k,\Delta}/C_0)\,n^{k-1-k/\Delta}$.

The edge bound is the classical counting bound, due to Alon, Capalbo, Kohayakawa, R\"odl, Ruci\'nski and Szemer\'edi~\cite{ACKRRS2000} for graphs and used by Nenadov~\cite{Nenadov2024} for $k$-graphs: there are too many non-isomorphic unions of $\Delta$ perfect matchings for a sparse $G$ to contain them all. The degree bound follows from $\Delta(G)\ge k\,e(G)/v(G)$.

## Fixed clique size cannot reach the optimal exponent

The clique size $q=R^{(k)}_t(r_0)$ in Theorem~(thm:main) grows as $\varepsilon\to0$. This is forced, even for one colour, because a bounded clique cannot host a locally tree-like regular $k$-graph cheaply.

**Proposition.** 
Let $k,\Delta\ge2$ and $q\ge k$, and let $J_q$ be a connected $\Delta$-regular $k$-graph on $m_q$ vertices whose vertex--edge incidence graph has girth greater than $2q$. Put $\eta_*:=k/(\Delta m_q)$, fix $C_0\ge1$ and $\eta<\eta_*$, and let $\eta_0:=\max(\eta,0)$. There is $C=C(k,\Delta,q,m_q,C_0)>0$ such that the following holds for all $n\ge m_q+q$, $N\in[n,C_0n]$ and $\tilde p\in[0,1]$ with $\binom Nq\tilde p\le N^{k-k/\Delta+\eta}$. If $H_n$ consists of $\lfloor n/m_q\rfloor$ disjoint copies of $J_q$ and $G\sim\Gcl(N,q,\tilde p)$, then
\[
  \Pr(H_n\subseteq G)\le C\,n^{\frac\Delta k\eta_0m_q-1}.
\]
In particular, this probability tends to $0$ as $n\to\infty$ with $k,\Delta,q,J_q,C_0,\eta$ fixed.

Such $J_q$ exist. For $k,\Delta\ge3$, take a connected component of a $(\Delta,k)$-biregular bipartite graph of girth greater than $2q$~\cite{FLSUW1995} and read each vertex of degree $k$ as an edge on its neighbours. For $(k,\Delta)=(2,2)$, take $J_q:=C_{q+1}$. For $k=2$ and $\Delta\ge3$, take a connected component of a $(\Delta,\Delta)$-biregular graph of girth greater than $q$ from~\cite{FLSUW1995}, viewed as a $\Delta$-regular graph; its incidence graph is its subdivision, of girth greater than $2q$. For $\Delta=2$ and $k\ge3$, subdivide every edge of a connected $(k,k)$-biregular graph of girth greater than $q$, and read each original vertex as an edge on its $k$ subdivision vertices. Thus, for fixed $q$, hosts $\Gcl(N,q,\tilde p)$ on $O(n)$ vertices with $\mathbb E\,e(G)=O(n^{k-k/\Delta+c})$ and $c<\eta_*$ are with high probability not $(n,\Delta,1)$-partition universal.

**Proof.** 
If $A\subseteq V(J_q)$ has $1\le a\le q$ vertices, the incidence graph induced by $A$ and the edges of $J_q[A]$ has no cycle, since a cycle there would have length at most $2a\le2q$. A forest with $a+e(J_q[A])$ vertices and $k\,e(J_q[A])$ edges gives
\begin{equation}
  (k-1)\,e(J_q[A])\le a-1 .
\end{equation}
For a copy $J'$ of $J_q$ in $G$, choose for each edge $e$ of $J'$ a clique $Q(e)\in\cA$ containing it, let $Q_1,\dots,Q_L$ be the distinct chosen cliques, $A_i:=Q_i\cap V(J')$, $a_i:=|A_i|\in[k,q]$ and $e_i$ the number of edges assigned to $Q_i$. Then $\sum_ie_i=\frac\Delta km_q$ and $a_i\ge(k-1)e_i+1$ by~(eq:forest). Since $k-1-\frac k\Delta+\eta_0\ge0$ and $e_i\ge1$,
\[
  \Bigl(k-\frac k\Delta+\eta_0\Bigr)-a_i\le\Bigl(k-1-\frac k\Delta+\eta_0\Bigr)e_i-(k-1)e_i=\Bigl(\eta_0-\frac k\Delta\Bigr)e_i,
\]
and summing gives $\sum_i(k-\frac k\Delta+\eta_0-a_i)\le-m_q+\frac\Delta k\eta_0m_q$. Fix the vertex images (at most $N^{m_q}$ choices), the number $L\le\frac\Delta km_q$ and the sets $A_1,\dots,A_L$ (at most $2^{m_qL}$ choices). With $C_q:=(2q)^q$, each $Q_i$ then has at most $\binom{N-a_i}{q-a_i}=\binom q{a_i}\binom Nq/\binom N{a_i}\le C_qN^{-a_i}\binom Nq$ choices, and distinct cliques are present with probability $\tilde p^L$. So the number $Z$ of copies of $J_q$ in $G$ satisfies, with $C'':=C''(k,\Delta,q,m_q)$,
\[
  \mathbb EZ\le C''N^{m_q}\max_{L,(a_1,\dots,a_L)}\prod_{i=1}^L\Bigl(\tbinom Nq\tilde pN^{-a_i}\Bigr)\le C''N^{m_q+\sum_i(k-k/\Delta+\eta_0-a_i)}\le C''N^{\frac\Delta k\eta_0m_q}.
\]
As $H_n\subseteq G$ forces $Z\ge n/(2m_q)$, Markov's inequality and $N\le C_0n$ give the bound, and $\frac\Delta k\eta_0m_q<1$.

## Verification and Acknowledgments

The language models Gemini 4 Carbon, Gemini 4 Neon, and Claude Opus 5.5 did the heavy lifting on both the proof and the prose; the author claims no mastery of the subject. A computer-checked Lean proof of the bound $\hat r_t(H)\le n^{3/2-1/44}$ of Corollary~(cor:cubic)(cor:cubic:a), for every $t\ge2$, every large $n$ and every $n$-vertex graph $H$ with $\Delta(H)\le3$, is archived at <https://doi.org/10.5281/zenodo.25538898>. It follows the route of this note at $(k,\Delta,s,\theta)=(2,3,6,\frac{11}6)$ and builds, for each such $H$, a host with $O_t(n^{16/11}(\log n)^2)$ edges. The Lean proof is conditional: it takes as explicit hypotheses the R\"odl--Schacht regularity lemma~\cite{RS2007} and counting lemma~\cite{RS2007b}, the extension lemma of Cooley, Fountoulakis, K\"uhn and Osthus~\cite{CFKO2009}, and the dense counting and extension lemmas of Kohayakawa, R\"odl and Skokan~\cite{KRS2002}, and proves everything else, including the Campos--Cheng container lemma. The remaining results, for general $(k,\Delta)$, the optimal exponent, the lower bound and Proposition~(prop:fixedq), are proved in prose only.

## References

- **[AB2022]** P.~Allen and J.~B\"ottcher, *Partition universality for graphs of bounded degeneracy and degree*, preprint (2022), [arXiv:2211.15819](https://arxiv.org/abs/2211.15819).

- **[ACKRRS2000]** N.~Alon, M.~Capalbo, Y.~Kohayakawa, V.~R\"odl, A.~Ruci\'nski, and E.~Szemer\'edi, *Universality and tolerance*, Proceedings of the 41st Annual Symposium on Foundations of Computer Science (FOCS), IEEE, 2000, 14--21.

- **[AC2008]** N.~Alon and M.~Capalbo, *Optimal universal graphs with deterministic embedding*, Proceedings of the Nineteenth Annual ACM-SIAM Symposium on Discrete Algorithms (SODA), 2008, 373--378.

- **[CC2026]** M.~Campos and X.~Cheng, *Containers meets Park--Pham*, preprint (2026), [arXiv:2612.07914](https://arxiv.org/abs/2612.07914).

- **[CDMM2026]** M.~Campos, G.~Dahia, J.~P.~Marciano, and G.~O.~Mota, *Size-Ramsey for bounded-degree graphs via containers*, preprint (2026), [arXiv:2612.15401](https://arxiv.org/abs/2612.15401).

- **[CNT2022]** D.~Conlon, R.~Nenadov, and M.~Truji\'c, *The size-Ramsey number of cubic graphs*, Bull. Lond. Math. Soc. **54** (2022), 2135--2150.

- **[CFKO2009]** O.~Cooley, N.~Fountoulakis, D.~K\"uhn, and D.~Osthus, *Embeddings and Ramsey numbers of sparse $k$-uniform hypergraphs*, Combinatorica **29** (2009), 263--297.

- **[DP2025]** N.~Dragani\'c and K.~Petrova, *Size-Ramsey numbers of graphs with maximum degree three*, J. Lond. Math. Soc. (2) **111** (2025), Paper No. e70116.

- **[FLSUW1995]** Z.~F\"uredi, F.~Lazebnik, \'A.~Seress, V.~A.~Ustimenko, and A.~J.~Woldar, *Graphs of prescribed girth and bi-degree*, J. Combin. Theory Ser. B **64** (1995), 228--239.

- **[KRSS2011]** Y.~Kohayakawa, V.~R\"odl, M.~Schacht, and E.~Szemer\'edi, *Sparse partition universal graphs for graphs of bounded degree*, Adv. Math. **226** (2011), 5041--5065.

- **[KRS2002]** Y.~Kohayakawa, V.~R\"odl, and J.~Skokan, *Hypergraphs, quasi-randomness, and conditions for regularity*, J. Combin. Theory Ser. A **97** (2002), 307--352.

- **[Le2026OneDensity]** L.~V.~H.~Le, *A $\delta$-free cover-probability inequality and spanning $1$-density universality in random graphs*, preprint (2026), Hexagon~2612.04122, [doi:10.5281/zenodo.25362255](https://doi.org/10.5281/zenodo.25362255).

- **[Le2026Hypergraph]** L.~V.~H.~Le, *Linear-sized containers, partition universality, and size-Ramsey numbers of bounded-degree uniform hypergraphs*, preprint (2026), Hexagon~2612.06284, [doi:10.5281/zenodo.25516210](https://doi.org/10.5281/zenodo.25516210).

- **[Nenadov2024]** R.~Nenadov, *Hypergraph universality via branching random walks*, Israel J. Math., to appear, [arXiv:2411.19432](https://arxiv.org/abs/2411.19432).

- **[RR1995]** V.~R\"odl and A.~Ruci\'nski, *Threshold functions for Ramsey properties*, J. Amer. Math. Soc. **8** (1995), 917--942.

- **[RS2007]** V.~R\"odl and M.~Schacht, *Regular partitions of hypergraphs: regularity lemmas*, Combin. Probab. Comput. **16** (2007), 833--885.

- **[RS2007b]** V.~R\"odl and M.~Schacht, *Regular partitions of hypergraphs: counting lemmas*, Combin. Probab. Comput. **16** (2007), 887--901.
