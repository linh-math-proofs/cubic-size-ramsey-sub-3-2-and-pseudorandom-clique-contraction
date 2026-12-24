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

Fix integers $k,\Delta,t\ge 2$. We prove that for every $\varepsilon>0$ and every $n$ there is a $k$-uniform hypergraph on $O(n)$ vertices with $O(n^{k-k/\Delta+\varepsilon})$ edges such that in every $t$-colouring of its edges some colour class contains every $n$-vertex $k$-graph of maximum degree at most $\Delta$. A counting argument shows that the exponent $k-k/\Delta$ cannot be lowered, even without colours. For cubic graphs this gives $\hat r_t(H)\le n^{4/3+o(1)}$, improving the bound $n^{3/2+o(1)}$ of Dragani\'c and Petrova and of Campos, Dahia, Marciano and Mota; for every $\Delta\ge 4$ it improves the latter authors' exponent $2-2(\Delta-1)/(\Delta^2+\Delta-4)$ to $2-2/\Delta+o(1)$. The host is the $k$-shadow of a random family of large cliques. We absorb every dense piece of bounded order into one edge of an auxiliary padded uniform hypergraph, so that hypergraph containers, together with Ramsey's theorem inside each clique, control all colourings at once.

## Introduction

The size-Ramsey number $\hat r_t(H)$ of a graph $H$ is the least number of edges of a graph $G$ such that every $t$-colouring of $E(G)$ contains a monochromatic copy of $H$. For $n$-vertex graphs of maximum degree $\Delta$, Kohayakawa, R\"odl, Schacht and Szemer\'edi~\cite{KRSS2011} proved $\hat r_t(H)\le n^{2-1/\Delta+o(1)}$, and Allen and B\"ottcher~\cite{AB2022} improved this to $n^{2-1/(\Delta-1)+o(1)}$. For cubic graphs, Conlon, Nenadov and Truji\'c~\cite{CNT2022} proved $\hat r_2(H)\le n^{8/5+o(1)}$, and Dragani\'c and Petrova~\cite{DP2025} proved $\hat r_2(H)\le n^{3/2+o(1)}$. Very recently, Campos, Dahia, Marciano and Mota~\cite[Theorem~1.1]{CDMM2026} replaced sparse regularity by hypergraph containers and proved, for all $\Delta\ge3$ and $t\ge2$,
\begin{equation}
  \hat r_t(H)\le C n^{2-\frac{2(\Delta-1)}{\Delta^2+\Delta-4}}(\log n)^3 ,
\end{equation}
which is again $n^{3/2}$ up to logarithms when $\Delta=3$. All these bounds come from *partition-universal* hosts, graphs whose every $t$-colouring has a colour class containing all $n$-vertex graphs of maximum degree $\Delta$. A universal graph must have $\Omega(n^{2-2/\Delta})$ edges by a counting argument~\cite{ACKRRS2000}, so for $\Delta=3$ there was a gap between $n^{4/3}$ and $n^{3/2}$.

The obstruction at $n^{3/2}$ is local density. A host built from $G(N,p)$ must, by the $0$-statement of R\"odl and Ruci\'nski~\cite{RR1995}, have $p\gtrsim N^{-1/m_2(F)}$ for every fixed $F$ that $H$ may contain, so already a single copy of $K_4$ forces $p\gtrsim N^{-2/5}$ and hence $N^{8/5}$ edges; and since a non-regular graph such as $K_{\Delta+1}$ minus an edge can be attached to the rest of $H$ by a single edge, the components that can be removed before running containers are only the regular ones~\cite[Section~6]{CDMM2026}. Dragani\'c and Petrova~\cite{DP2025} and Campos, Dahia, Marciano and Mota therefore use hosts adapted to cliques, but the non-regular dense pieces still cost the exponent in~(eq:cdmm).

We close the gap in the exponent for every $\Delta$ and every uniformity. Write $k$-graph for a $k$-uniform hypergraph, $\hat r^{(k)}_t$ for the size-Ramsey number of $k$-graphs, and call a $k$-graph $G$ *$(n,\Delta,t)$-partition universal* if every $t$-colouring of $E(G)$ has a colour class containing a copy of every $k$-graph $H$ with $v(H)\le n$ and $\Delta(H)\le\Delta$.

**Theorem.** 
Fix integers $k,\Delta,t\ge2$ and $\varepsilon>0$. There are $C_0,C>0$ such that for every $n\ge1$ there is an $(n,\Delta,t)$-partition universal $k$-graph $G$ on $\lceil C_0n\rceil$ vertices with
\[
  e(G)\le Cn^{k-k/\Delta+\varepsilon}\qquad\text{and}\qquad \Delta(G)\le Cn^{k-1-k/\Delta+\varepsilon}.
\]
Consequently, $\min\{e(G): G \text{ is } (n,\Delta,t)\text{-partition universal}\}=n^{k-k/\Delta+o(1)}$, and every $n$-vertex $k$-graph $H$ with $\Delta(H)\le\Delta$ satisfies $\hat r^{(k)}_t(H)\le n^{k-k/\Delta+o(1)}$.

The matching lower bound is Proposition~(prop:lower). For graphs, Theorem~(thm:optimal) gives the following.

**Corollary.** 
Fix $t\ge2$.

  
- Every $n$-vertex graph $H$ with $\Delta(H)\le3$ satisfies $\hat r_t(H)\le n^{4/3+o(1)}$, and the least number of edges of an $(n,3,t)$-partition universal graph is $n^{4/3+o(1)}$. With an explicit logarithmic factor, there are $(n,3,t)$-partition universal graphs on $O_t(n)$ vertices with $O_t(n^{10/7}(\log n)^2)$ edges.
  
- For every $\Delta\ge4$, every $n$-vertex graph $H$ with $\Delta(H)\le\Delta$ satisfies $\hat r_t(H)\le n^{2-2/\Delta+o(1)}$. This improves the exponent in~(eq:cdmm) by $\frac{4(\Delta-2)}{\Delta(\Delta^2+\Delta-4)}$.

For $3$-graphs of maximum degree $4$, Theorem~(thm:optimal) gives $\hat r^{(3)}_t(H)\le n^{9/4+o(1)}$. Remark~(rem:nr) explains in what sense these bounds go below the exponent dictated by non-regular dense pieces, for every $(k,\Delta)\ne(2,2)$.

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

The proof has three components. *The lift* (Lemma~(lem:lift)) replaces $H$ by an $r_0$-uniform, $r_0$-partite hypergraph $H^{(r_0)}$: it merges blocks of edges of $H$ whenever the $\theta$-excess $(|E|-1)-\theta(|V|-k)$ of their union exceeds the sum of their own excesses, which keeps blocks connected and of order at most $s$, and it pads each block with fresh dummy vertices to an $r_0$-set. Merging stops when no family of blocks violates the padded density bound $m_{(r_0)}(H^{(r_0)})\le\theta^{(r_0)}:=((r_0-k)+1/\theta)^{-1}$, and the container exponent $r_0-1/\theta^{(r_0)}$ attached to this bound equals $k-1/\theta$. *The containers* (Theorem~(thm:containers)) are built for the single-edge pattern $K^{(r_0)}_{r_0}$, so a container is small precisely when it has few edges; the required supersaturation (Theorem~(thm:supersat)) is an embedding of $H^{(r_0)}$ into any dense $r_0$-graph that avoids a prescribed sparse family of partial copies, proved with hypergraph regularity. *The host* (Section~(sec:host)) supplies the edges of the auxiliary $r_0$-graph: by Ramsey's theorem each chosen $q$-clique contains an $r_0$-set whose $k$-shadow is monochromatic, so a bad colouring yields, for every colour, an $H^{(r_0)}$-free $r_0$-graph. Its fingerprints are few and its containers meet at most a quarter of all $q$-sets, and a union bound over fingerprints finishes the proof.

### Why this design

Three simpler choices fail: the first shapes the lift, the other two the host. First, padding each edge of $H$ separately would make the auxiliary density of a padded $K_4$ equal to $5/(5r_0-8)$, so the container exponent would be $r_0-(5r_0-8)/5=8/5$, no better than $m_2(K_4)=5/2$ allows. Merging is what moves dense pieces out of the threshold, and it has to be generic rather than gadget-specific. A gadget rule that contracts only triangle clusters fails: in $K_4$ with one edge subdivided ($K_4-e$ plus a vertex joined to the two vertices of degree $2$ of $K_4-e$; $5$ vertices and $7$ edges), contracting the diamond $K_4-e$ into one block on $4$ vertices still leaves three blocks (the $4$-vertex diamond and the two edges incident to the subdividing vertex) on $5$ vertices with lifted $r_0$-density $m_{(r_0)}=(3-1)/((5+(r_0-4)+2(r_0-2))-r_0)=2/(2r_0-3)$ (corresponding to incremental density $(3-1)/((5-2)-(4-2))=2$), which would give container exponent $r_0-(2r_0-3)/2=3/2$. Triangle-free subcubic graphs such as $K_{3,3}-e$, with $m_2(K_{3,3}-e)=7/4$, offer no triangle to contract at all.

Second, the host must range over *all* $q$-subsets of $[N]$. For a fixed edge-disjoint family of cliques there are algebraic (modular-sum Steiner) packings with a subfamily of positive density that contains no copy of a fixed bounded-degree configuration in which some dense block has more than $k$ interface vertices, that is, vertices lying in edges outside the block. Any $k$ vertices of such a block fix the packing clique containing them, so its remaining vertices are forced, and a modular constraint pushes them outside the subfamily.

Blow-ups fail as well. Let $G_0$ be a sparse $k$-graph on $N/q$ vertices admitting a $(t-1)$-colouring without monochromatic $K^{(k)}_{k+1}$, such as $G^{(k)}(N/q,p)$ below the Ramsey threshold of $K^{(k)}_{k+1}$, and add a complete $k$-graph inside each part of the blow-up $G_0[q]$. For $t\ge3$ and $\Delta\ge k$ (in particular for all graphs with $\Delta\ge2$), colour $1$ takes all these internal cliques, whose components have only $q$ vertices, while colours $2,\dots,t$ lift the colouring of $G_0$, so no colour contains the $k$-graph formed by a copy of $K^{(k)}_{k+1}$ and a disjoint loose path on more than $q$ vertices, whose maximum degree is $k\le\Delta$. Finally, the clique size $q$ must grow with $\varepsilon$: Proposition~(prop:fixedq) shows that for every fixed $q$ the host $\Gcl(N,q,\tilde p)$ misses the exponent $k-k/\Delta$ by a positive amount.

\medskip
We use two external inputs besides Ramsey's theorem and Chernoff and Hoeffding bounds: the strong hypergraph regularity lemma of R\"odl and Schacht~\cite[Theorem~17]{RS2007} together with the counting and extension lemmas for regular complexes of Cooley, Fountoulakis, K\"uhn and Osthus~\cite[Section~4]{CFKO2009}, and the container lemma of Campos and Cheng~\cite[Theorems~1.1 and~A.1]{CC2026}.

**Companion paper and shared material..** 
This note builds on and shares core machinery with our companion paper~\cite{Le2026Hypergraph}, which develops $k$-density containers and partition universality for $k \ge 3$ in $G^{(k)}(N,p)$ and computes extremal $k$-densities. Specifically, the following components are shared with or adapted from~\cite{Le2026Hypergraph}: the dense-block lift (Lemma~(lem:lift)), the avoiding-embedding and supersaturation theorem (Proposition~(prop:embed) and Theorem~(thm:supersat)), the Campos--Cheng weight-to-count container lemma and container theorem (Lemma~(lem:cover) and Theorem~(thm:containers)), the random $q$-clique percolation proof (Theorem~(thm:main)), and the counting lower bound (Proposition~(prop:lower)). What is new in this note is the extension covering the graph case $k = 2$ (yielding $\hat r_t(H) \le n^{4/3+o(1)}$ for cubic graphs and $\hat r_t(H) \le n^{2-2/\Delta+o(1)}$ for all $\Delta \ge 4$, Corollary~(cor:cubic)), the explicit maximum-degree bound in Theorem~(thm:main)(main:b), the non-regular density comparison (Remark~(rem:nr)), and the proof that a fixed clique size $q$ cannot reach the optimal exponent $k - k/\Delta$ (Proposition~(prop:fixedq), Section~(sec:fixedq)). For a complementary $1$-density spanning universality result in random graphs, see~\cite{Le2026OneDensity}.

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
  \node at (3.67,0.45) {dummies $D_j$};
  \draw[green!40!black,rounded corners=10pt,thick,dashed] (-0.6,-1.15) rectangle (4.8,1.55);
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

## Avoiding embeddings in dense uniform hypergraphs

Throughout this section and the next, $r\ge3$ is an integer (we apply the results with $r=r_0\ge5$). A container argument needs more than one copy of $H$ in a dense $r$-graph $X$: it needs a copy avoiding a given family $\cY$ of partial copies, provided $\cY$ is sparse in the following sense. For $\emptyset\ne Y\subseteq E(K^{(r)}_N)$, let $G_Y$ be the $r$-graph formed by the edges of $Y$, and let
\[
  \cY_{y,\kappa}:=\bigl\{Y\in\cY\setminus\{\emptyset\}: v(G_Y)=y,\ 2(G_Y)\text{ has }\kappa\text{ components}\bigr\};
\]
note $\cY_{y,\kappa}=\emptyset$ unless $y\ge r\kappa$. An injective homomorphism $\phi\colon H\to X$ is *$\cY$-avoiding* if no nonempty $Y\in\cY$ satisfies $Y\subseteq\phi(E(H))$.

The exponent $y-\kappa+1$ in the hypothesis below is the scaling balance of the vertex-by-vertex embedding. When a new vertex $h$ is placed in a cluster of size $\ell$, a forbidden $Y$ through $h$ is located by choosing roots for its other $\kappa-1$ components (at most $\ell^{\kappa-1}$ choices) and then at most $((r-1)\Delta)^{y-\kappa}$ breadth-first choices, while pinning down its other $y-1$ vertices costs a factor $\ell^{-(y-1)}$ in the count of partial embeddings. The forbidden extensions are therefore a small fraction of the roughly $\ell$ choices for $h$ provided that $|\cY_{y,\kappa}|\le(\varepsilon_*\ell)^{y-\kappa+1}$ for a small $\varepsilon_*$ (Proposition~(prop:embed)), which absorbs these branching factors. Since the proof places $H$ in clusters of size $\ell\ge n/\varepsilon_*$, this is implied by the hypothesis $|\cY_{y,\kappa}|\le n^{y-\kappa+1}$ below.

**Theorem.** 
For all integers $r\ge3$, $\Delta\ge2$ and every $\alpha\in(0,1)$ there is $C_1=C_1(r,\Delta,\alpha)\ge2$ such that the following holds for all $n\ge0$ and $N\ge C_1n$. Let $X$ be an $r$-graph on $N$ vertices with $e(X)>\alpha\binom Nr$, let $H\subseteq K^{(r)}_r[n]$ satisfy $v(H)\le n$ and $\Delta(H)\le\Delta$, and let $\cY\subseteq2^{E(X)}$ satisfy $|\cY_{y,\kappa}|\le n^{y-\kappa+1}$ for all $y,\kappa\ge1$. Then there is a $\cY$-avoiding embedding of $H$ into $X$.

Because $H$ is $r$-partite and the pattern $K^{(r)}_r$ is a single edge, we need only one regular polyad of $X$: any edge of $X$ that survives regularity cleaning spans $r$ distinct clusters, and $H$ is embedded into the regular complex around it.

### Regular complexes

We use the setting of Cooley, Fountoulakis, K\"uhn and Osthus~\cite[Sections~2--3]{CFKO2009}. An *$r$-complex* $\cJ$ is a down-closed family of vertex subsets of sizes $2,\dots,r$; we write $E_i(\cJ)$ for its $i$-edges, $e_i(\cJ):=|E_i(\cJ)|$, $\cJ_i$ for the $i$-graph $(V(\cJ),E_i(\cJ))$, and $|\cJ|:=|V(\cJ)|$. Distances and components refer to $\cJ_2$. For an $r$-graph $H$, $\partial H$ is the complex of all subsets of size $2,\dots,r$ of edges of $H$, so $(\partial H)_2=2(H)$ and $E_r(\partial H)=E(H)$. Every vertex lies in at most $\Delta(H)\binom{r-1}{i-1}$ $i$-edges of $\partial H$, so all degrees in $\partial H$, and in $2(H)$, are below $\Dcx:=\Delta2^r$. For $U\subseteq V(H)$, let $(\partial H)[U]$ be the induced subcomplex, consisting of the edges of $\partial H$ contained in $U$; then $((\partial H)[U])[W]=(\partial H)[W]$ for $W\subseteq U$, and $E_r((\partial H)[U])=E(H[U])$.

An $(r,r)$-complex $\cG$ on disjoint classes $W_1,\dots,W_r$ of size $\ell$ is *$(\mathbf d,\delta_r,\delta,r_{\mathrm{reg*})$-regular}, with $\mathbf d=(d_r,\dots,d_2)$, if, writing $W_S:=\bigcup_{u\in S}W_u$ for $S\subseteq[r]$, each $\cG_2[W_S]$ with $S\in\binom{[r]}2$ is $(d_2,\delta)$-regular, each $\cG_i[W_S]$ with $3\le i\le r-1$ and $S\in\binom{[r]}i$ is $(d_i,\delta,1)$-regular with respect to $\cG_{i-1}[W_S]$, and $\cG_r$ is $(d_r,\delta_r,r_{\mathrm{reg}})$-regular with respect to $\cG_{r-1}$, in the sense of~\cite{CFKO2009}. If $E_r(\cG)\neq\emptyset$, then by down-closure $\cG$ has an $i$-edge on every $W_S$ with $|S|=i$; hence every $r$-partite $H$ with partition $\psi\colon V(H)\to[r]$ is compatible with $\cG$.

Fix such $\cG$, $H$, $\psi$ and a family $\cY$. For $U\subseteq V(H)$ let $\Phi_\cY(U)$ be the set of injective complex embeddings $\varphi\colon(\partial H)[U]\to\cG$ with $\varphi(u)\in W_{\psi(u)}$ for all $u$ and $Y\not\subseteq\varphi(E(H[U]))$ for all nonempty $Y\in\cY$, and put $\sigma(U):=|\Phi_\cY(U)|$, with $\sigma(\emptyset)=1$. Restriction maps $\Phi_\cY(U)$ into $\Phi_\cY(W)$ for every $W\subseteq U$; we call this *hereditary restriction*.

We prove the counting inequality~(eq:step) below for every subset $U$ and every $h\in U$, using induced subcomplexes, rather than along a single vertex ordering. The reason is the subtraction of forbidden extensions: it deletes an arbitrary $(y-1)$-set $W\subseteq U\setminus\{h\}$, and comparing $\sigma(U\setminus(\{h\}\cup W))$ with $\sigma(U\setminus\{h\})$ requires~(eq:step) for the vertices of $W$ in an arbitrary order.

**Proposition.** 
Let $r\ge3$ and $\Delta\ge2$, set $\Dcx:=\Delta2^r$, let $d_r\in(0,1]$ with $1/d_r\in\mathbb N$, and let $\alpha'\in(0,\frac1{4\Dcx^5}]$. Suppose $r_{\mathrm{reg}},\ell_0\in\mathbb N$ and $c,\varepsilon_*,d_2,\dots,d_{r-1},\delta,\delta_r>0$ with $1/d_i\in\mathbb N$ satisfy
\[
  1/\ell_0\ll1/r_{\mathrm{reg}},\delta\ll\min\{\delta_r,d_2,\dots,d_{r-1}\}\le\delta_r\ll\alpha'\ll d_r,1/\Dcx,1/r,
\]
and, with $\bmin:=(1-\alpha')d_r^{\Delta}\prod_{i=2}^{r-1}d_i^{\Delta\binom{r-1}{i-1}}$,
\[
  c\le\tfrac{\alpha'}8\bmin,\qquad \varepsilon_*\le\min\Bigl(\tfrac{\alpha'}6,\ \bigl(\tfrac{\bmin}{2(r-1)\Delta}\bigr)^{r/(r-1)}\Bigr),\qquad \ell_0\ge1/\bmin .
\]
Let $\ell\ge\ell_0$, let $\cG$ be a $(\mathbf d,\delta_r,\delta,r_{\mathrm{reg}})$-regular $(r,r)$-complex on classes of size $\ell$ with $E_r(\cG)\ne\emptyset$, let $H$ be $r$-partite with $v(H)\le c\ell$ and $\Delta(H)\le\Delta$, and let $|\cY_{y,\kappa}|\le(\varepsilon_*\ell)^{y-\kappa+1}$ for all $y,\kappa\ge1$. Then for every $U\subseteq V(H)$ and $h\in U$,
\begin{equation}
  \sigma(U)\ \ge\ (1-\alpha')\,\ell\,\Bigl(\prod_{i=2}^rd_i^{\,e_i((\partial H)[U])-e_i((\partial H)[U\setminus\{h\}])}\Bigr)\,\sigma(U\setminus\{h\}).
\end{equation}
In particular $\sigma(V(H))\ge(\bmin\ell)^{v(H)}\ge1$, so a $\cY$-avoiding embedding of $H$ into $\cG_r$ exists.

**Proof.** 
We may discard the members of $\cY$ not contained in $E_r(\cG)$. Set $\beta:=\alpha'/16$, $\varepsilon_r:=\min\bigl((\alpha'/12)^2,\frac1{100}d_r^{2\Dcx^3}\bigr)$ and
\[
  \varepsilon_{r-1}:=\frac{\varepsilon_r^2}{256}\Bigl(\prod_{i=2}^rd_i\Bigr)^{4(2\Dcx^4+\Dcx^2)},
\]
and take $1/r_{\mathrm{reg}},\delta$ small and $\ell_0\ge2\Dcx^4\varepsilon_{r-1}^{-1/2}\prod_{i=2}^rd_i^{-2\Dcx^4}$ large enough that the Complex Counting, Extension, Dense Counting and Dense Extension Lemmas of~\cite[Section~4]{CFKO2009} apply to subcomplexes of order at most $\Dcx^5$ with errors $\beta,\varepsilon_r,\varepsilon_{r-1},\alpha'$. Note that $(1-\alpha')^m\ge\frac12$ for $m\le2\Dcx^5$, and that adding one vertex $w$ to $S\subseteq V(H)$ creates at most $\Delta$ $r$-edges and $\Delta\binom{r-1}{i-1}$ $i$-edges, so
\begin{equation}
  (1-\alpha')\prod_{i=2}^rd_i^{\,e_i((\partial H)[S\cup\{w\}])-e_i((\partial H)[S])}\ \ge\ \bmin .
\end{equation}

We prove~(eq:step) by strong induction on $|U|$. Fix $U$ and $h\in U$, let $U':=U\setminus\{h\}$, $J:=(\partial H)[U]$ and $J_h:=(\partial H)[U']$. For induced subcomplexes $J_1\subseteq J_2\subseteq J$ and a copy $H_1$ of $J_1$ in $\cG$, write $|H_1\to J_2|$ for the number of partition-respecting extensions of $H_1$ to a copy of $J_2$ (ignoring $\cY$), $|H_1\to J_2|^{(r-1)}$ for the same count for the complexes truncated below level $r$, $|H_1\to_\cY J_2|$ for the number of $\varphi\in\Phi_\cY(V(J_2))$ extending $H_1$, $|J_1|_\cG:=|\emptyset\to J_1|$ for the number of partition-respecting copies of $J_1$ in $\cG$, and
\[
  \overline{|J_1\to J_2|}:=\ell^{|J_2|-|J_1|}\prod_{i=2}^rd_i^{e_i(J_2)-e_i(J_1)}
\]
(with $\overline{|J_1\to J_2|}^{(r-1)}$ omitting $i=r$). Let $\cE_{\mathrm{all}}(U)$ be the set of partition-respecting embeddings of $J$ whose restriction to $U'$ lies in $\Phi_\cY(U')$, and $\cE_{\mathrm{bad}}(U):=\cE_{\mathrm{all}}(U)\setminus\Phi_\cY(U)$. Injectivity excludes fewer than $v(H)\le c\ell\le\frac{\alpha'}8\bmin\ell$ images for $h$. Let $\cC$ be the component of $J$ containing $h$, $\cC_h:=\cC-h$ and $\cD:=J-\cC$.

*When $h$ is isolated in $J$,* no edge of $J$ contains $h$, so $\cE_{\mathrm{bad}}(U)=\emptyset$ and $\sigma(U)\ge(1-\alpha')\ell\,\sigma(U')$.

*When $2\le|\cC|<\Dcx^5$,* we have $J=\cC\sqcup\cD$ and $J_h=\cC_h\sqcup\cD$. Call a copy $C_h$ of $\cC_h$ atypical if $|C_h\to\cC|\neq(1\pm\beta)\overline{|\cC_h\to\cC|}$. By the CFKO Counting and Extension Lemmas, at most a $\beta$-fraction of the at most $(1+\beta)\ell^{|\cC_h|}\prod_{i=2}^rd_i^{e_i(\cC_h)}$ copies of $\cC_h$ are atypical.

Hereditary restriction injects the maps $\varphi'\in\Phi_\cY(U')$ with atypical restriction into the product $\mathrm{Atyp}(\cC_h)\times\Phi_\cY(V(\cD))$, where $\mathrm{Atyp}(\cC_h)$ is the set of atypical copies. Iterating~(eq:step) $|\cC_h|$ times gives
\[
  \sigma(U')\ge(1-\alpha')^{|\cC_h|}\ell^{|\cC_h|}\prod_{i=2}^rd_i^{e_i(\cC_h)}\sigma(V(\cD)).
\]
Hence at most $3\beta\sigma(U')$ maps $\varphi'$ are atypical. Each typical $\varphi'$ has at least $(1-\beta)\overline{|\cC_h\to\cC|}-c\ell$ extensions, and $c\ell\le\frac{\alpha'}8\overline{|\cC_h\to\cC|}$ by~(eq:bmin), so
\begin{equation}
  |\cE_{\mathrm{all}}(U)|\ \ge\ \Bigl(1-\frac{3\alpha'}8\Bigr)\,\ell\,\Bigl(\prod_{i=2}^rd_i^{\,e_i(J)-e_i(J_h)}\Bigr)\,\sigma(U').
\end{equation}

*When $|\cC|\ge\Dcx^5$,* the component reaches distance $4$ from $h$, and we localise to three shells. A component this large cannot be extended in one step by the CFKO lemmas, which apply to complexes of bounded order. Bounding extensions directly from the first shell would lose factors $\prod_{i=2}^{r-1}d_i^{-O(1)}$, which $\varepsilon_r$ cannot absorb because $\delta_r$, and with it $\varepsilon_r$, comes before $d_2,\dots,d_{r-1}$ in the hierarchy. We therefore buffer through the vertices at distances $1$, $2$ and $3$: for useful pairs, counting at level $r-1$ cancels every factor $d_2,\dots,d_{r-1}$ and leaves only $d_r^{-\Dcx^3}$, which $\varepsilon_r$ beats, while the non-useful pairs are controlled by $\varepsilon_{r-1}$, which is chosen after $d_2,\dots,d_{r-1}$.

 The outer shell is taken at distance $3$ for two reasons. No edge of $J$ joins vertices whose distances from $h$ differ by $2$ or more, so the vertices at distance $3$ separate the inner shells from the rest of $J_h$ and extensions factor through them; for the same reason they are non-adjacent to the vertices at distance $1$, so the pairs of copies considered below range over a product of copy sets and the Markov step applies.

Let $\cN_h$ and $\cN_h^*$ be the subcomplexes induced by the vertices at distance $1$ and $3$ from $h$, let $\cB:=J[\{h\}\cup V(\cN_h)]$ and $\cF:=J[\{x:\mathrm{dist}(h,x)\in\{1,2,3\}\}]$, and put $J_h^-:=J_h-\cN_h$, $J_h^*:=J_h-(\cF-\cN_h^*)$ and $J_h':=J_h^*-\cN_h^*$. Then $|\cN_h|\le\Dcx$, $|\cN_h^*|\le\Dcx^3$ and $|\cF|\le2\Dcx^3$. No edge of $J$ meets two vertices whose distances from $h$ differ by at least $2$, so $e_i(J)-e_i(J_h)=e_i(\cB)-e_i(\cN_h)$ and $e_i(J_h)=e_i(J_h^*)+e_i(\cF)-e_i(\cN_h^*)$; moreover at most $\Delta\Dcx^2<\Dcx^3$ $r$-edges of $\cF$ lie outside $\cN_h\cup\cN_h^*$.

Let $\cT$ be the set of copies $N_h$ of $\cN_h$ with $|N_h\to\cB|=(1\pm\varepsilon_r)\overline{|\cN_h\to\cB|}$; by the CFKO Extension Lemma all but an $\varepsilon_r$-fraction of copies lie in $\cT$. Call a pair $(N_h,N_h^*)$ of disjoint copies *useful* if $|N_h\cup N_h^*\to\cF|^{(r-1)}=(1\pm\varepsilon_{r-1})\overline{|\cN_h\cup\cN_h^*\to\cF|}^{(r-1)}$. By the CFKO Counting, Dense Counting and Dense Extension Lemmas, at most $2\sqrt{\varepsilon_{r-1}}|\cN_h|_\cG|\cN_h^*|_\cG$ pairs are not useful, so by Markov's inequality the set $\cU$ of copies $N_h$ with at most $2\varepsilon_{r-1}^{1/4}|\cN_h^*|_\cG$ non-useful partners has $|\cN_h|_\cG-|\cU|\le\varepsilon_{r-1}^{1/4}|\cN_h|_\cG$.

*Copies $N_h\in\cU$.* Hereditary restriction gives
\[
  |N_h\to_\cY J_h|\le\sum_{N_h^*}|N_h\cup N_h^*\to\cF|\cdot|N_h^*\to_\cY J_h^*| .
\]
For useful partners we bound
\[
  |N_h\cup N_h^*\to\cF|\le|N_h\cup N_h^*\to\cF|^{(r-1)}\le2d_r^{-\Dcx^3}\,\overline{|\cN_h\cup\cN_h^*\to\cF|}
\]
and use $\sum_{N_h^*}|N_h^*\to_\cY J_h^*|=\sigma(V(J_h^*))$; iterating~(eq:step) from $V(J_h^*)$ to $U'$ bounds this part by $6d_r^{-\Dcx^3}\sigma(U')/|\cN_h|_\cG$. For the other partners we use $|N_h\cup N_h^*\to\cF|\le\ell^{|\cF|-|\cN_h|-|\cN_h^*|}$ and $|N_h^*\to_\cY J_h^*|\le\sigma(V(J_h'))$; iterating~(eq:step) from $V(J_h')$ to $U'$ with
\[
  \bmin^{2\Dcx^3}\ge\tfrac12\Bigl(\prod_{i=2}^rd_i\Bigr)^{\Dcx^4}\qquad\text{and}\qquad\varepsilon_{r-1}^{1/4}=\tfrac14\sqrt{\varepsilon_r}\Bigl(\prod_{i=2}^rd_i\Bigr)^{2\Dcx^4+\Dcx^2}
\]
bounds this part by $\sigma(U')/|\cN_h|_\cG$. Hence $|N_h\to_\cY J_h|\le10d_r^{-\Dcx^3}\sigma(U')/|\cN_h|_\cG$ for $N_h\in\cU$.

*Copies $N_h\notin\cU$.* Iterating~(eq:step) from $V(J_h^-)$ to $U'$ gives $|N_h\to_\cY J_h|\le\sigma(V(J_h^-))\le2\prod_{i=2}^rd_i^{-\Dcx^2}\sigma(U')/|\cN_h|_\cG$.

*Summing.* Since $10\varepsilon_rd_r^{-\Dcx^3}\le\sqrt{\varepsilon_r}$ and $2\varepsilon_{r-1}^{1/4}\prod_{i=2}^rd_i^{-\Dcx^2}\le\frac12\sqrt{\varepsilon_r}$, summing over $N_h\notin\cT$ gives
\[
  \sum_{N_h\notin\cT}|N_h\to_\cY J_h|\le2\sqrt{\varepsilon_r}\,\sigma(U').
\]
Every remaining $\varphi'$ restricts to a copy in $\cT$ and so has at least $(1-\varepsilon_r)\overline{|\cN_h\to\cB|}-c\ell$ extensions. Since $c\ell\le\frac{\alpha'}8\overline{|\cN_h\to\cB|}$ by~(eq:bmin), $e_i(J)-e_i(J_h)=e_i(\cB)-e_i(\cN_h)$, and $\varepsilon_r\le(\alpha'/12)^2$, the same deduction as in the small-component case gives~(eq:all).

*Subtracting bad extensions.* It remains to bound $|\cE_{\mathrm{bad}}(U)|$ when $h$ is not isolated. A bad $\varphi$ satisfies $Y\subseteq\varphi(E(H[U]))$ for some $Y\in\cY_{y,\kappa}$ with $\varphi(h)\in V(G_Y)$.

The preimage $W:=\varphi^{-1}(V(G_Y))\setminus\{h\}\subseteq U'$ and the bijection $\varrho:=\varphi|_{W\cup\{h\}}$ onto $V(G_Y)$ are determined by: the image $\varrho(h)$ (at most $y$ choices); the preimages of the least vertices of the other $\kappa-1$ components of $2(G_Y)$ (fewer than $\ell^{\kappa-1}$ choices); and a breadth-first search through the remaining $y-\kappa$ vertices, each preimage being one of at most $(r-1)\Delta$ neighbours in $2(H)$ of its parent's preimage.

Given $(W,\varrho)$, hereditary restriction and $y-1$ applications of~(eq:step) and~(eq:bmin) bound the number of extensions by $\sigma(U'\setminus W)\le(\bmin\ell)^{1-y}\sigma(U')$. The powers of $\ell$ combine to $\ell^{(y-\kappa+1)+(\kappa-1)+(1-y)}=\ell$, so, using $y-\kappa\ge\frac{r-1}ry$, $\varepsilon_*^{(r-1)/r}(r-1)\Delta/\bmin\le\frac12$ and $\sum_{y\ge3}y^22^{-y}=\frac92$,
\[
  |\cE_{\mathrm{bad}}(U)|\le\ell\,\sigma(U')\sum_{y\ge r}\sum_{\kappa\le y/r}y\,\varepsilon_*^{y-\kappa+1}\bigl((r-1)\Delta\bigr)^{y-\kappa}\bmin^{1-y}\le\frac{3\varepsilon_*}2\bmin\ell\,\sigma(U').
\]
By $\varepsilon_*\le\alpha'/6$ and~(eq:bmin), this is at most $\frac{\alpha'}4\ell\prod_{i=2}^rd_i^{e_i(J)-e_i(J_h)}\sigma(U')$. Subtracting from~(eq:all) and using $1-\frac{3\alpha'}8-\frac{\alpha'}4>1-\alpha'$ proves~(eq:step).

**Proof (Proof of Theorem~(thm:supersat)).** 
Assume $n\ge1$ and put $\Dcx:=\Delta2^r$. Set $d_r:=1/\lceil8/\alpha\rceil$ and $\eta:=\alpha/8$, choose $\alpha'\in(0,\frac1{4\Dcx^5}]$ and $\delta_r^{\mathrm{emb}}\in(0,\frac12d_r]$ as required by Proposition~(prop:embed), and let $\delta_r^{\mathrm{reg}}:=\min(\frac12\delta_r^{\mathrm{emb}},\frac\alpha{16r!})$. For each $\mathbf a=(a_1,\dots,a_{r-1})\in\mathbb N^{r-1}$, with $d_i=1/a_i$ for $2\le i\le r-1$ (here $a_1$ is the number of clusters), choose $r_{\mathrm{reg}}(\mathbf a)$ and $\delta^{\mathrm{emb}}(\mathbf a)$ valid for Proposition~(prop:embed) and for the CFKO Dense Counting Lemma at level $r$ with error $\frac13$.

Let $(T_0,m_0)$ be given by the R\"odl--Schacht regularity lemma~\cite[Theorem~17]{RS2007} applied with the parameters $r$, $\eta$, $\delta_r^{\mathrm{reg}}$, $r_{\mathrm{reg}}(\cdot)$ and $\delta^{\mathrm{emb}}(\cdot)$. Define
\[
  \bmin^*:=(1-\alpha')d_r^\Delta\prod_{i=2}^{r-1}T_0^{-\Delta\binom{r-1}{i-1}},\qquad c:=\frac{\alpha'\bmin^*}8,
\]
and
\[
  \varepsilon_*:=\min\Bigl(\frac{\alpha'}6,\Bigl(\frac{\bmin^*}{2(r-1)\Delta}\Bigr)^{r/(r-1)}\Bigr),
\]
and let $\ell_0^*$ be the maximum over $\mathbf a\in[T_0]^{r-1}$ of the thresholds $\ell_0(\mathbf a)$ required by Proposition~(prop:embed) and the Dense Counting Lemma, taken with
\[
  \ell_0(\mathbf a)\ge\max\Bigl(6,\ \frac1{\bmin^*},\ \frac{6r\,r_{\mathrm{reg}}(\mathbf a)}{(\delta_r^{\mathrm{emb}})^{3}}\prod_{i=2}^{r-1}a_i^{\binom ri}\Bigr).
\]
Set
\[
  C_1:=\max\Bigl(2,\ \frac{8r\,T_0!}{\alpha},\ m_0+T_0!,\ 2r^2,\ 2T_0\ell_0^*,\ \frac{2T_0}{\min(c,\varepsilon_*)}\Bigr).
\]

*Cleaning.* Delete fewer than $T_0!$ vertices so that the remaining number $m\ge m_0$ is divisible by $T_0!$, and apply~\cite[Theorem~17]{RS2007}. We obtain $\mathbf a\in[T_0]^{r-1}$ and an equitable partition $\cP$ with clusters of size $\ell:=m/a_1\ge N/(2T_0)\ge\ell_0^*$, so that $v(H)\le n\le\min(c,\varepsilon_*)\ell$, with respect to which $X$ is $(\delta_r^{\mathrm{reg}},r_{\mathrm{reg}}(\mathbf a))$-regular. Write $\delta:=\delta^{\mathrm{emb}}(\mathbf a)$, $r_{\mathrm{reg}}:=r_{\mathrm{reg}}(\mathbf a)$ and $d_i:=1/a_i$ for $2\le i\le r-1$. Delete the edges meeting the removed vertices, the non-transversal edges, the edges in irregular polyads and the edges in polyads of relative density below $\alpha/4$. Together these are fewer than $\frac{5\alpha}8\binom Nr<e(X)$ edges, so some edge $e_0=\{v_1,\dots,v_r\}$ survives.

*The complex.* The vertices of $e_0$ lie in $r$ distinct clusters $W_1,\dots,W_r$. For $2\le j\le r-1$ and $S\in\binom{[r]}j$, let $\cG_j[W_S]$ be the cell of $\cP^{(j)}$ containing $\{v_u:u\in S\}$. By equitability these are regular of densities $d_j$. Let $\hat P_0:=\cG_{r-1}$ be the polyad of $e_0$, and let $\cK_r(\hat P_0)$ be the set of $r$-sets spanning a clique in $\hat P_0$. By the CFKO Dense Counting Lemma, $|\cK_r(\hat P_0)|\ge\frac23\ell^r\prod_{i=2}^{r-1}d_i^{\binom ri}$. On $\hat P_0$ the $r$-graph $X$ is $(\delta_r^{\mathrm{reg}},r_{\mathrm{reg}})$-regular with density $d^{\mathrm{orig}}\ge\alpha/4$.

*Slicing.* Keep each edge of $X$ in $\cK_r(\hat P_0)$ independently with probability $d_r/d^{\mathrm{orig}}\le\frac12$. For each $r_{\mathrm{reg}}$-tuple $\mathbf Q$ of subgraphs of $\hat P_0$ (at most $2^{r_{\mathrm{reg}}r\ell^{r-1}}$ of them) with $K:=|\cK_r(\mathbf Q)|>\delta_r^{\mathrm{emb}}|\cK_r(\hat P_0)|$, the expected number of kept edges is $(d_r\pm\frac12\delta_r^{\mathrm{emb}})K$. Hoeffding's inequality and a union bound give failure probability at most
\[
  2\exp\Bigl(r_{\mathrm{reg}}r\ell^{r-1}\ln2-\frac{(\delta_r^{\mathrm{emb}})^3}3\ell^r\prod_{i=2}^{r-1}d_i^{\binom ri}\Bigr)\le2\exp\bigl((\ln2-2)r_{\mathrm{reg}}r\ell^{r-1}\bigr)<1 .
\]
A successful outcome is a $(\mathbf d,\delta_r^{\mathrm{emb}},\delta,r_{\mathrm{reg}})$-regular complex $\cG$ with $\emptyset\ne E_r(\cG)\subseteq E(X)$, and Proposition~(prop:embed) embeds $H$ into $\cG_r\subseteq X$ avoiding $\cY$.

## Containers for the lifted hypergraph

For a family $\cY$ of nonempty sets and $q_0>0$, put $w_{q_0}(\cY):=\sum_{Y\in\cY}q_0^{|Y|}$. A family $\cY\subseteq2^{E(X)}\setminus\{\emptyset\}$ *covers* the copies of $H$ in $X$ if no embedding of $H$ into $X$ is $\cY$-avoiding. The next lemma converts the cover weight supplied by the Campos--Cheng container lemma into the count hypothesis of Theorem~(thm:supersat); the only input on $H$ is $m_{(r)}(H)\le\theta$.

**Lemma.** 
Fix $r\ge3$, $\Delta\ge2$ and $\alpha\in(0,1)$, let $C_1$ be as in Theorem~(thm:supersat), and put $\delta:=(2C_1)^{-r}$ and $C_{\mathrm{wt}}:=(2C_1)^{r-1}$. Let $\theta\ge\frac1{r-1}$, $n\ge1$, $N\ge C_1n$, let $H\subseteq K^{(r)}_r[n]$ satisfy $v(H)\le n$, $\Delta(H)\le\Delta$ and $m_{(r)}(H)\le\theta$, and let $q_0\ge C_{\mathrm{wt}}N^{-1/\theta}$. If $X$ is an $N$-vertex $r$-graph and $\cY$ covers the copies of $H$ in $X$ with $w_{q_0}(\cY)<\delta q_0N^r$, then $e(X)\le\alpha\binom Nr$.

**Proof.** 
If $e(H)=0$ the cover hypothesis is impossible, so assume $e(H)\ge1$. Put $n':=\lfloor N/C_1\rfloor\ge n$, so $N<2C_1n'$, and add isolated vertices to $H$ to obtain $H_{\mathrm{pad}}$ on $n'$ vertices; it still lies in $K^{(r)}_r[n']$ and has the same $m_{(r)}$. Discard from $\cY$ every member that is not contained in the edge image of some copy of $H$. Then $w_{q_0}(\cY)<q_0(n')^r$ and each $G_Y$ is isomorphic to a subgraph of $H$.

Fix $y,\kappa$ with $\cY_{y,\kappa}\neq\emptyset$; then $y\ge r\kappa$. If $q_0\ge1$, then $|\cY_{y,\kappa}|<(n')^r\le(n')^{y-\kappa+1}$. If $q_0<1$, split $Y\in\cY_{y,\kappa}$ into its components $Y_1,\dots,Y_\kappa$ with $y_i$ vertices and $m_i$ edges. A breadth-first traversal gives $y_i-r\le(r-1)(m_i-1)$, and $m_{(r)}(H)\le\theta$ gives $(m_i-1)/\theta\le y_i-r$, so $q_0^{m_i-1}\ge C_{\mathrm{wt}}^{m_i-1}N^{-(y_i-r)}$. Multiplying, and using $C_{\mathrm{wt}}=(2C_1)^{r-1}$ and $N<2C_1n'$, we get $q_0^{|Y|-\kappa}\ge(n')^{-(y-r\kappa)}$. Also $1/\theta\le r-1$ gives $q_0>(n')^{-(r-1)}$, hence $q_0^{|Y|-1}\ge(n')^{-(y-\kappa-r+1)}$. Comparing with $w_{q_0}(\cY_{y,\kappa})<q_0(n')^r$ yields $|\cY_{y,\kappa}|<(n')^{y-\kappa+1}$.

If $e(X)>\alpha\binom Nr$, Theorem~(thm:supersat) applied to $H_{\mathrm{pad}}$ and $n'$ would give a $\cY$-avoiding copy, a contradiction.

**Theorem.** 
Fix $r\ge3$, $\Delta\ge2$ and $\alpha\in(0,1)$. There is $C=C(r,\Delta,\alpha)\ge8$ such that for every real $\theta\ge\frac1{r-1}$, all $n\ge1$ and $N\ge Cn$, and every $H\subseteq K^{(r)}_r[n]$ with $v(H)\le n$, $\Delta(H)\le\Delta$ and $m_{(r)}(H)\le\theta$, there are a family $\cS\subseteq2^{E(K^{(r)}_N)}$ and $r$-graphs $X_S$ on $[N]$, $S\in\cS$, such that:

  
-  $|S|\le CN^{r-1/\theta}L(N,H)$ for every $S\in\cS$;
  
-  for every $H$-free $r$-graph $G$ on $[N]$ there is $S\in\cS$ with $S\subseteq E(G)\subseteq E(X_S)$;
  
-  $e(X_S)\le\alpha\binom Nr$ for every $S\in\cS$.

**Proof.** 
Let $C_1,\delta,C_{\mathrm{wt}}$ be as in Lemma~(lem:cover), $A_1:=1024\,rC_{\mathrm{wt}}/(\delta\,r!)$ and $C:=\lceil\max(C_1,8,A_1)\rceil$. If $e(H)=0$ there is nothing to prove, and if $e(H)=1$ take $\cS=\{\emptyset\}$ and $X_\emptyset$ empty. Assume $m_H:=e(H)\ge2$, put $M:=\binom Nr$ and $q_0:=C_{\mathrm{wt}}N^{-1/\theta}$, and let $\cH_H$ be the $m_H$-uniform hypergraph on $E(K^{(r)}_N)$ whose edges are the edge sets of copies of $H$. Write $\cI(\cH_H)$ for its family of independent sets, which are exactly the edge sets of $H$-free $r$-graphs on $[N]$.

If $q_0\ge\delta$, take $\cS:=\cI(\cH_H)$ and $X_S:=([N],S)$. Property~(cont:c) follows from Theorem~(thm:supersat) with $\cY=\emptyset$, and $|S|\le M\le(q_0/\delta)M<A_1N^{r-1/\theta}L(N,H)$.

If $q_0<\delta<\frac12$, apply the Campos--Cheng container lemma to $\cH_H$ with parameters $(q_0,\delta)$. It yields maps $f$ and $g$ with $f(I)\subseteq I\subseteq g(f(I))$ for every $I\in\cI(\cH_H)$, and we let $\cS:=f(\cI(\cH_H))$ be the image of $f$. When $m_H\le(\ln N)\ln(em_H)$, so that $L(N,H)=m_H$, we use~\cite[Theorem~A.1]{CC2026}, which gives $|S|\le8m_Hq_0M/\delta\le A_1N^{r-1/\theta}L(N,H)$. Otherwise $L(N,H)=(\ln N)\ln(em_H)$, and~\cite[Theorem~1.1]{CC2026} gives
\[
  |S|\le2^8(\log_2M)(\log_2m_H)\frac{q_0M}\delta\le A_1N^{r-1/\theta}L(N,H),
\]
since $\log_2M<2r\ln N$ and $\log_2m_H<2\ln(em_H)$. In both cases, every $S\in\cS$ has the form $S=f(I)$, and the same theorem provides a cover $\cF$ of $\cH_H[g(S)]$ with $w_{q_0}(\cF)\le\delta q_0|g(S)|<\delta q_0N^r$. Set $X_S:=([N],g(S))$. The nonempty members of $\cF$ contained in $g(S)$ still cover the copies of $H$ in $X_S$, so Lemma~(lem:cover) gives $e(X_S)\le\alpha\binom Nr$.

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

*A bad colouring produces small containers.* Suppose $E(G)=E(G_1)\sqcup\dots\sqcup E(G_t)$ and each $G_c$ misses some $H_c\in\cF^*$. Since $q=R^{(k)}_t(r_0)$, every $Q\in\cA$ contains an $r_0$-set $M(Q)$ with $\binom{M(Q)}k\subseteq E(G_{c(Q)})$ for some colour $c(Q)$; fix one such pair for each $Q$. Let $\cM_c$ be the $r_0$-graph with edges $\{M(Q):Q\in\cA,\ c(Q)=c\}$. Then $\partial_k\cM_c\subseteq G_c$, so $\cM_c$ is $H_c^{(r_0)}$-free by Lemma~(lem:lift)(lift:c), and Theorem~(thm:containers)(cont:b) gives $S_c\in\cS_{H_c}$ with $S_c\subseteq E(\cM_c)\subseteq E(X_c)$, where $X_c:=X_{H_c,S_c}$. Let $\cQ_{\mathrm{bad}}$ be the set of $q$-sets containing an edge of some $X_c$. Since $\binom N{r_0}\binom{N-r_0}{q-r_0}=Q_{r_0}M_q$,
\[
  |\cQ_{\mathrm{bad}}|\le t\alpha\tbinom N{r_0}\tbinom{N-r_0}{q-r_0}=t\alpha Q_{r_0}M_q=\tfrac14M_q .
\]
Every $Q\in\cA$ has $M(Q)\in E(X_{c(Q)})$, so $\cA\subseteq\cQ_{\mathrm{bad}}$. In particular no bad colouring exists when $\tilde p=1$.

*Union bound.* Let $\tilde p<1$ and $S:=\bigcup_cS_c$, so $|S|\le m_{\mathrm{fp}}:=\lfloor tC_2N^{k-1/\theta}L(N,n)\rfloor\le\beta\mu$. For each $W\in S$ choose $Q(W)\in\cA$ with $M(Q(W))=W$; as $Q\mapsto M(Q)$ is a function, $W\mapsto Q(W)$ is injective, and $\cA_0:=\{Q(W):W\in S\}\subseteq\cA$ has $|\cA_0|=|S|$. Given $(H_1,\dots,H_t)$ and $\cA_0$ of size $\ell$, recording $M(Q)\in\binom Q{r_0}$ and the set $\{c:M(Q)\in S_c\}$ for each $Q\in\cA_0$ determines $(S_1,\dots,S_t)$, hence $\cQ_{\mathrm{bad}}$, in at most $(2^tQ_{r_0})^\ell$ ways. For each choice, as $\cA_0$ is disjoint from the complement of $\cQ_{\mathrm{bad}}$,
\[
  \Pr(\cA_0\subseteq\cA\subseteq\cQ_{\mathrm{bad}})\le\tilde p^{\,\ell}(1-\tilde p)^{3M_q/4}\le\tilde p^{\,\ell}e^{-3\mu/4}.
\]
Put $a:=2^tQ_{r_0}$. Since $\binom{M_q}\ell(a\tilde p)^\ell\le(ea\mu/\ell)^\ell$, the map $x\mapsto(ea\mu/x)^x$ increases on $(0,\beta\mu]$, and $m_{\mathrm{fp}}\le\beta\mu$, we have
\[
  \sum_{\ell\le m_{\mathrm{fp}}}\tbinom{M_q}\ell(a\tilde p)^\ell\le(m_{\mathrm{fp}}+1)\Bigl(\frac{ea}\beta\Bigr)^{\beta\mu}\le\Bigl(\frac{e^2a}\beta\Bigr)^{\beta\mu}\le e^{\mu/4}
\]
by the choice of $\beta$. Moreover, we have $t\Delta n\ln n\le\frac{t\Delta}2NL(N,n)\le\frac\mu{16}$. The first inequality is trivial for $n=1$, and for $n\ge2$ it follows from $N\ge8n$ and $\ln N>2$ for either value of $L(N,n)$; the second uses $k-1/\theta>1$ and $C'\ge8t\Delta$. Summing over all choices bounds the probability of a bad colouring by $e^{\mu/4+\mu/4-3\mu/4}=e^{-\mu/4}$. Together with the edge bound this proves~(main:a), and subtracting the degree failure probability proves~(main:b), as $1-2e^{-20}-\frac14>\frac12$.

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
Part~(a) except the explicit bound, and part~(b), are Theorem~(thm:optimal) with $k=2$; the gain in~(b) is the identity $\frac2\Delta-\frac{2(\Delta-1)}{\Delta^2+\Delta-4}=\frac{4(\Delta-2)}{\Delta(\Delta^2+\Delta-4)}$. For the explicit bound, take $k=2$, $\Delta=3$, $s=8$ and $\theta=\frac74$ in Theorem~(thm:main). A connected subgraph on $v\ge9$ vertices of a graph $H$ with $\Delta(H)\le3$ has at most $\lfloor3v/2\rfloor$ edges, so $\mtail(H)\le\max_{v\ge9}(\lfloor3v/2\rfloor-1)/(v-2)$; the values at $v=9,10$ are $\frac{12}7$ and $\frac74$, and for $v\ge11$ the bound $\frac32+\frac2{v-2}\le\frac{31}{18}$ applies, so $\mtail(H)\le\frac74$. The host has $O_t(n^{2-4/7}(\ln(en))^2)=O_t(n^{10/7}(\log n)^2)$ edges.

**Remark.** 
Put
\[
  \tnr(k,\Delta):=\max\Bigl\{\frac{e(J)-1}{v(J)-k}:\ J\text{ a }k\text{-graph, not }\Delta\text{-regular},\ \Delta(J)\le\Delta,\ e(J)\ge2\Bigr\}.
\] Dense non-regular pieces cannot be removed before running containers, and for $k=2$ the exponent in~(eq:cdmm) is exactly $2-1/\tnr(2,\Delta)$, attained by $K_{\Delta+1}$ minus an edge, for which $\tnr(2,\Delta)=\frac{\Delta^2+\Delta-4}{2(\Delta-1)}$. Theorem~(thm:optimal) improves on $k-1/\tnr(k,\Delta)$ by the positive amount $\frac k\Delta-\frac1{\tnr(k,\Delta)}$ for every $(k,\Delta)\neq(2,2)$, because $\tnr(k,\Delta)>\frac\Delta k$.

For $\Delta=2$ and $k\ge3$, two $k$-edges sharing $k-1$ vertices give $\tnr\ge1>\frac2k$. For $\Delta\ge3$, let $v:=k(\Delta+1)$ and $e^*:=\Delta(\Delta+1)-1\le\binom vk$, and take a $k$-graph on $[v]$ with $e^*$ edges minimising $\sum_u\deg(u)^2$. If two vertices $x,y$ satisfy $\deg(x)\ge\deg(y)+2$, then some $(k-1)$-set $S\not\ni x,y$ has $S\cup\{x\}$ an edge and $S\cup\{y\}$ not, and swapping these lowers the sum; so all degrees lie in $\{\Delta-1,\Delta\}$, the degree sum $\Delta v-k$ shows the graph is not $\Delta$-regular, and $\tnr(k,\Delta)\ge\frac{e^*-1}{v-k}=\frac\Delta k+\frac{\Delta-2}{k\Delta}$.

**Proposition.** 
For all $k,\Delta\ge2$ there is $c_{k,\Delta}>0$ such that for every $n\ge k$, every $k$-graph $G$ containing a copy of every $k$-graph $H$ with $v(H)\le n$ and $\Delta(H)\le\Delta$ satisfies $e(G)\ge c_{k,\Delta}n^{k-k/\Delta}$. If moreover $v(G)\le C_0n$, then $\Delta(G)\ge(kc_{k,\Delta}/C_0)\,n^{k-1-k/\Delta}$.

For graphs this counting bound is classical~\cite{ACKRRS2000}; the same argument works for every $k$.

**Proof.** 
The degree bound follows from $\Delta(G)\ge ke(G)/v(G)$. For $(k,\Delta)=(2,2)$, a perfect matching on $2\lfloor n/2\rfloor$ vertices gives $e(G)\ge n/3$. Otherwise $\gamma:=k-1-\frac k\Delta>0$; let
\[
  N_0:=\max\Bigl(2k,\ \Bigl\lceil\Bigl(\frac{2^{\Delta+1}k!\,e^{k+1}}k\Bigr)^{1/\gamma}\Bigr\rceil\Bigr),\qquad c_{k,\Delta}:=\min\Bigl((2N_0)^{-(k-k/\Delta)},\ \frac\Delta{2^{\Delta+1+k}k!\,e^{k+1}}\Bigr).
\]
For $n<2N_0$ a single edge suffices. For $n\ge2N_0$ let $m:=\lfloor n/k\rfloor$, $n':=km\ge\max(n/2,N_0)$ and $D:=\Delta m$. Unions of $\Delta$ perfect matchings of $K^{(k)}_{n'}$ are $k$-graphs without isolated vertices, of maximum degree at most $\Delta$ and with at most $D$ edges; each arises from at most $2^{\Delta D}$ tuples of matchings. Dividing by $(n')!$ for relabelling, they contain at least
\[
  \frac{((n')!)^{\Delta-1}}{2^{\Delta D}(k!)^D(m!)^\Delta}\ \ge\ \Bigl(\frac k{2^\Delta k!\,e^k}(n')^\gamma\Bigr)^D
\]
pairwise non-isomorphic members. Each embeds into $G$, and since it has no isolated vertices, its edge image, a set of at most $D$ edges of $G$, determines it up to isomorphism. Hence the count is at most $\binom{e(G)+D}D\le(e(e(G)+D)/D)^D$. Taking $D$-th roots and using $(n')^\gamma\ge N_0^\gamma$ gives $e(G)+\frac{\Delta n'}k\ge\frac\Delta{2^\Delta k!\,e^{k+1}}(n')^{k-k/\Delta}\ge\frac{2\Delta n'}k$, so $e(G)\ge\frac\Delta{2^{\Delta+1}k!\,e^{k+1}}(n')^{k-k/\Delta}\ge c_{k,\Delta}n^{k-k/\Delta}$.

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

The language models Gemini 4 Carbon, Gemini 4 Neon, and Claude Opus 5.5 did the heavy lifting on both the proof and the prose; the author claims no mastery of the subject.

## References

- **[AB2022]** P.~Allen and J.~B\"ottcher, *Partition universality for graphs of bounded degeneracy and degree*, preprint (2022), [arXiv:2211.15819](https://arxiv.org/abs/2211.15819).

- **[ACKRRS2000]** N.~Alon, M.~Capalbo, Y.~Kohayakawa, V.~R\"odl, A.~Ruci\'nski, and E.~Szemer\'edi, *Universality and tolerance*, Proceedings of the 41st Annual Symposium on Foundations of Computer Science (FOCS), IEEE, 2000, 14--21.

- **[CC2026]** M.~Campos and X.~Cheng, *Containers meets Park--Pham*, preprint (2026), [arXiv:2612.07914](https://arxiv.org/abs/2612.07914).

- **[CDMM2026]** M.~Campos, G.~Dahia, J.~P.~Marciano, and G.~O.~Mota, *Size-Ramsey for bounded-degree graphs via containers*, preprint (2026), [arXiv:2612.15401](https://arxiv.org/abs/2612.15401).

- **[CNT2022]** D.~Conlon, R.~Nenadov, and M.~Truji\'c, *The size-Ramsey number of cubic graphs*, Bull. Lond. Math. Soc. **54** (2022), 2135--2150.

- **[CFKO2009]** O.~Cooley, N.~Fountoulakis, D.~K\"uhn, and D.~Osthus, *Embeddings and Ramsey numbers of sparse $k$-uniform hypergraphs*, Combinatorica **29** (2009), 263--297.

- **[DP2025]** N.~Dragani\'c and K.~Petrova, *Size-Ramsey numbers of graphs with maximum degree three*, J. Lond. Math. Soc. (2) **111** (2025), Paper No. e70116.

- **[FLSUW1995]** Z.~F\"uredi, F.~Lazebnik, \'A.~Seress, V.~A.~Ustimenko, and A.~J.~Woldar, *Graphs of prescribed girth and bi-degree*, J. Combin. Theory Ser. B **64** (1995), 228--239.

- **[KRSS2011]** Y.~Kohayakawa, V.~R\"odl, M.~Schacht, and E.~Szemer\'edi, *Sparse partition universal graphs for graphs of bounded degree*, Adv. Math. **226** (2011), 5041--5065.

- **[Le2026OneDensity]** L.~V.~H.~Le, *A $\delta$-free cover-probability inequality and spanning $1$-density universality in random graphs*, preprint (2026), Hexagon~2612.04122, [doi:10.5281/zenodo.25362255](https://doi.org/10.5281/zenodo.25362255).

- **[Le2026Hypergraph]** L.~V.~H.~Le, *Linear-sized containers, partition universality, and size-Ramsey numbers of bounded-degree uniform hypergraphs*, preprint (2026), Hexagon~2612.06284, [doi:10.5281/zenodo.25516210](https://doi.org/10.5281/zenodo.25516210).

- **[RR1995]** V.~R\"odl and A.~Ruci\'nski, *Threshold functions for Ramsey properties*, J. Amer. Math. Soc. **8** (1995), 917--942.

- **[RS2007]** V.~R\"odl and M.~Schacht, *Regular partitions of hypergraphs: regularity lemmas*, Combin. Probab. Comput. **16** (2007), 833--885.
