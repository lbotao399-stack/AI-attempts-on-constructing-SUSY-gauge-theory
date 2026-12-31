# The cluster form of one integration step, the first density, and the transport of insertions

This document belongs to the lattice construction of N = 1 SU(2) super Yang–Mills theory. It contains the proofs of the
statements on the exact expansion of one renormalization step that the older text (`ch05.tex`, `ch08.tex`) took from outside:

* (a) the exact representation of one step as scalar × comparison action × families of disjoint components with flags;
* (b) the lemmas behind it: covariance, centre and guards; the logarithm and its tree bound; the activities; the scalar terms;
* (c) the bare plaquette density in the form used by the induction;
* (d) the transport of insertions.

## 0. What is proved, and from what

### 0.1 Results

| old label | here | status |
|---|---|---|
| `ext:ch5-gas` | Theorems 6.2 (finite lists), 6.3 (infinite lists), 6.4 (after the logarithm) | proved from the hypotheses (P), (L), (F), (A), (G) of §3 and (C) of §6.3; (E) of §6.3 is Theorem 5 of `rough.md`, proved from (J′) there |
| `ext:ch5-cov` (i), (ii), (iii) | Propositions 4.2, 4.4, 4.5 | proved from (P), (L), (F), (A); (F) contains a slightly sharper bound of second derivatives than the old text |
| `lem:ch5-firstsum`, `prop:ch5-tree` ("Lemma 12.1, (12.14)") | Lemmas 1.1–1.6 | proved, no hypothesis |
| `prop:ch5-activities`, `prop:ch5-large` ("§§11–12") | Theorem 7.4, Corollaries 7.5, 7.6 | proved from the same hypotheses |
| `lem:ch5-zeros` ("(13.12)") | Lemma 8.2 | proved, no hypothesis |
| `ext:ch5-response`, `prop:ch5-scalar` ("Lemma 13.1") | Propositions 8.1, 8.3 | proved from (P), (L), (F), (A) |
| `ext:ch5-startup`, `prop:ch5-startup` | Theorem 9.1 | proved; the only external facts are kernel bounds and the index theorem for the gluino projection |
| `inp:ch8-transfer` | Theorems 10.1, 10.2 | proved in a corrected form, see 0.2, item 4 |
| repaired reference field | Lemma 2.1 | proved, no hypothesis; replaces the older construction |

### 0.2 Gaps and differences from the quoted statements

1. **Energy.** The old text says: "the classical action is at least $c_Lt^2m'$ on a region with $m'$ seeds". It does not say
   what has been subtracted. What enters the expansion is the *difference* between the fine action (with the noise term) and
   the coarse comparison action near the seeds. With the masked action alone this difference can vanish near a rough fine field
   ([fluctuation.md](fluctuation.md), Prop. 3). We therefore give each bad plaquette a price in the norm of the exceptional terms, (3.3).
   The bound with prices is (E) in §6.3. It is proved in [rough.md](rough.md), Theorem 5, from (J′) there.
2. **Local form of the action.** The old text never defines the classical action $S_{\rm cl,s}$ on rough fields. We list what is
   needed as hypotheses (A) in §3 and (C) in §6.3. At the first level (A) is verified here (Lemma 3.1). At lower levels (A) and (C) are
   statements about the classical recursion and the low orders. They are not proved in this document.
3. **Gluino kernels.** Summability of the gluino kernels in a capped background, and the cost of a change of the reference state,
   are used in the form (G) of §3. The algebra is proved here (Lemmas 5.1, 5.2). The kernel bounds are proved in
   [kernels.md](../matter/kernels.md), for every choice of the graphs and scalars with the bounds (S) stated there.
4. **Transport.** The sentence "the transfer enlarges supports by a fixed number of sites and factorizes on distant even
   insertions" does not hold for the forward transfer $T_s$ of `ch08.tex` (fine insertion, conditioned on the coarse field):
   it already fails for a Gaussian chain (§10.3). It is true for the transpose, which evaluates coarse insertions on the fine lattice (Theorem 10.1).
   For $T_s$ the correct statement has exponentially decaying supports and an exponentially small joining term (Theorem 10.2).
   The places where `ch08.tex` uses the input are covered by this; `ch09.tex` uses exact factorization, but for the transpose.
5. **Repair.** The reference gluino state needs a gauge field with small plaquettes everywhere. We use a conditional Haar
   measure (Lemma 2.1). Its range is not bounded; it extends over a connected rough region. This is harmless in the
   expansion, because a rough region lies in one component. The repaired fields are used for the reference states only. The gluino column of
   the step is built with the fine field itself, not with a repaired field as `rem:ch3-aux` announces (Lemma 5.3 and §6.1).
6. **Derivatives in (F).** For variations of order $k\ge2$ the response `ext:ch5-cov`(iii) needs that derivatives of the fluctuation form
   in directions of size $t$ are of order $t^k$. The old text states only $K_0t$. We state the sharper form in (F). It is proved in `fluctuation.md`, Theorem 1(iv).
7. **Start.** With the action of `ch05.tex` ("at the bare level the classical part is $\sum_p\frac12r_p^2$") the difference
   between the Wilson action and the comparison action on good fields is zero, not of fifth order. The regular correction of
   the first density is then only the plaquette cutoff, of order $t^4$.

### 0.3 Conventions

One step $s+1\to s$ with ratio $L$, smoothing index $j$, stiffness $\alpha>0$ of the noise. $V$ is the fine, $U$ the coarse
field; $r(g)=\lVert1-g\rVert$, $\mathsf s(g)=\frac12r(g)^2$, $r_p(V)=r(V_p)$. The *cell* of a coarse site $y$ is the centred cube of side $L$ around the fine
site $Ly$, its *root*. Further $y=x_{s+1}$ (the comparison coupling; as a site $y$ is always coarse, no confusion arises),
$g=y^{-1/2}$, $S=S_{s+1}=\exp((\log\log y)^2)$, $t=gS$, $t'=t_s\le2t$, $b=b_s=\lceil(\log x_s)^2\rceil$. The coupling obeys

```math
\tfrac y2\le\mathrm{Re}\,\beta\le2y,\qquad |\mathrm{Im}\,\beta|\le\frac{3y}{(1+\log y)^{30}},\qquad\text{so } |\beta|\le3y. \tag{0.1}
```

Lie algebra elements are normed by the operator norm, $|X|^2=-\frac12\mathrm{Tr}X^2$ on $\mathfrak{su}(2)$. Distances are periodic maximum distances,
in coarse units unless said otherwise. A plaquette is *good* if $r_p\le t$ (fine), $r_p\le t'$ (coarse). A site is
*flagged* if it is a corner of a bad plaquette. $\mathrm{Bad}(V)$, $\mathrm{Bad}(U)$ are the sets of flagged sites.

**Constants and the order of choices.** (1) the orders $D,P,R$ with $R\ge6$, $P\ge2$, a finite list of cover exponents $A$, and $\delta=\frac14$;
(2) the noise threshold $\mathsf W=\mathsf W(j)$ and then $L$; (3) the slot weight $h$; (4) $y\ge y_0$; (5) the period, $n_s\ge b^2$. $C$ is absolute, $C_j$ depends on (1)
and $j$, $C_L,c_L$ on (1)–(2), $C',c'$ on (1)–(3). $p$ denotes any quantity with $0\le p\le C'(1+b+S)^{C'}$; it may change from line to line, finitely often. We use, for
$y\to\infty$ at fixed (1)–(3),

```math
p\,g^{\epsilon}\to0,\qquad g^{-n}p\,(e^{-c'b}+e^{-c'S^2})\to0,\qquad \frac{(1+b)^{n}(1+\log y)}{S}\to0 \qquad(\epsilon>0,\ n<\infty). \tag{0.2}
```

These hold because $\log(1+b)=O(\log\log y)$, $\log S=(\log\log y)^2$, $b\ge c(\log y)^2$. All statements "for $y\ge y_0$" have $y_0$ depending on (1)–(3), hence on the index $j$, and on nothing else. If $j$ grows along the sequence of lattices, a new index has to be introduced late enough; this is the delay of `ch05.tex`.

**Cover number.** $n(X)=n_b(X)$ is the least number of balls of radius $b$ with connected intersection graph whose union contains $X$. We put
$\mathsf v=(2b+1)^4$. Then $\mathrm{diam}X\le(2b+1)n(X)$, $|X|\le\mathsf v\,n(X)$, and $n(X\cup Y)\le n(X)+n(Y)$ if $X\cap Y\ne\emptyset$.

---

## 1. Combinatorics

Nothing in this section refers to gauge theory. $\Lambda$ is a finite set of sites and $\mathbb A$ a commutative Banach algebra with unit, $\lVert ab\rVert\le\lVert a\rVert\lVert b\rVert$. (Later $\mathbb A$ is
the even part of a finite Grassmann algebra.) A *label* $\ell$ has a nonempty *support* $X_\ell\subset\Lambda$. For a set $\mathsf A$ of labels $X_{\mathsf A}=\bigcup_{\ell\in\mathsf A}X_\ell$. $\mathsf A$ is
*connected* if the graph on $\mathsf A$ with an edge for each pair of intersecting supports is connected.

### Lemma 1.1 (connected decomposition)

Let $\mathfrak L$ be a finite set of labels and $w$ a function on the subsets of $\mathfrak L$ with values in $\mathbb A$, $w(\emptyset)=1$, such that

```math
w(\mathsf A\cup\mathsf B)=w(\mathsf A)\,w(\mathsf B)\qquad\text{whenever }X_{\mathsf A}\cap X_{\mathsf B}=\emptyset . \tag{1.1}
```

Then

```math
\sum_{\mathsf A\subset\mathfrak L}w(\mathsf A)=\sum_{\{\Gamma_1,\dots,\Gamma_k\}}\ \prod_{i=1}^kw(\Gamma_i), \tag{1.2}
```

where the right sum runs over the families ($k\ge0$) of nonempty connected subsets of $\mathfrak L$ with pairwise disjoint supports.

*Proof.* Map $\mathsf A$ to the family of its connected components. Different components have disjoint supports, since labels with intersecting supports lie in one
component. By (1.1) and induction $w(\mathsf A)=\prod w(\Gamma_i)$. The map is a bijection onto the families in (1.2); its inverse is the union: if the $\Gamma_i$ are connected
with disjoint supports, they are the components of their union. ∎

There is no product structure of $w$ inside a connected set. All local decisions (which terms are excluded near a seed, in which order operators act,
how a covariance is modified) may therefore enter $w$ in an arbitrary way, as long as (1.1) holds.

### Lemma 1.2 (Penrose)

For a connected graph $\mathcal G$ on $\{0,\dots,k\}$ let $\varphi(\mathcal G)=\sum_{\mathcal C}(-1)^{|\mathcal C|}$, the sum over connected subgraphs with all vertices, $|\mathcal C|$ the number of
edges. Then $|\varphi(\mathcal G)|$ is at most the number of spanning trees of $\mathcal G$.

*Proof.* For connected $\mathcal C$ let the layer of a vertex be its distance from $0$ in $\mathcal C$, and join each $v\neq0$ to its neighbour with the least label in the preceding layer. This
gives a spanning tree $\mathsf T(\mathcal C)$ with the same layers. For a spanning tree $\mathsf T$ let $\mathcal M(\mathsf T)$ be the set of edges of $\mathcal G$ outside $\mathsf T$ which join two vertices of equal layer of $\mathsf T$, or a vertex $v$ to a vertex of
the preceding layer with a label larger than that of the parent of $v$. Adding edges of $\mathcal M(\mathsf T)$ to $\mathsf T$ changes neither layers nor parents. Conversely, let $\mathsf T(\mathcal C)=\mathsf T$. An
edge of $\mathcal C$ joins vertices whose layers differ by at most one, and if they differ by one the lower vertex is not smaller in label than the parent. So $\mathsf T(\mathcal C)=\mathsf T$ iff $\mathsf T\subset\mathcal C\subset\mathsf T\cup\mathcal M(\mathsf T)$. The sum of
$(-1)^{|\mathcal C|}$ over this interval is $0$ or $(-1)^k$. ∎

### Lemma 1.3 (tree bound)

Let $\varepsilon(\ell)\ge0$ be weights of countably many labels, $A\ge0$,

```math
B=\sup_{x}\sum_{\ell:\,x\in X_\ell}\varepsilon(\ell)\,e^{(A+1)n(X_\ell)},\qquad 4\mathsf vB\le\tfrac12 .
```

For $k\ge0$ let $\Sigma_k(x)$ be the sum of $\frac1{k!}\sum_{\mathsf T}\prod_{i=0}^k\varepsilon(\ell_i)\,e^{An(X_{\ell_i})}$ over sequences $(\ell_0,\dots,\ell_k)$ with $x\in X_{\ell_0}$ and over trees $\mathsf T$ on $\{0,\dots,k\}$ such that $X_{\ell_i}\cap X_{\ell_{i'}}\ne\emptyset$ for the edges of $\mathsf T$. Then
$\Sigma_k(x)\le B(4\mathsf vB)^k$. Consequently

(i) $\displaystyle\sum_{\mathsf A}\ \prod_{\ell\in\mathsf A}\varepsilon(\ell)\ e^{An(X_{\mathsf A})}\le2B(4\mathsf vB)^{k_0}$, the sum over finite connected sets $\mathsf A$ with $x\in X_{\mathsf A}$ and at least $k_0+1$ elements;

(ii) $\displaystyle\sum_{k\ge k_0}\frac1{(k+1)!}\sum_{(\ell_0,\dots,\ell_k)}|\varphi(\mathcal G)|\prod_i\varepsilon(\ell_i)\,e^{An(\cup X_{\ell_i})}\le2B(4\mathsf vB)^{k_0}$, the sum over sequences with connected intersection graph $\mathcal G$ and $x\in\bigcup X_{\ell_i}$.

*Proof.* Orient $\mathsf T$ away from $0$ and sum from the outermost vertices inwards. A child of $i$ meets $X_{\ell_i}$ in one of at most $\mathsf v\,n(X_{\ell_i})$ sites. If $i$ has $q_i$ children this costs $(\mathsf v\,n(X_{\ell_i}))^{q_i}\le\mathsf v^{q_i}q_i!\,e^{n(X_{\ell_i})}$.
So $\mathsf T$ contributes at most $B^{k+1}\mathsf v^k\prod_iq_i!$. Now $\sum_{\mathsf T}\prod q_i!$ is the number of trees on $\{0,\dots,k\}$ with root $0$ and an ordering of the children of each vertex. This is $k!$ times the number of plane rooted
trees with $k$ edges, which is at most $4^k$ (code a tree by its contour walk with $2k$ steps up or down). This proves $\Sigma_k\le B(4\mathsf vB)^k$.

(i) A set of $k+1$ labels with a marked element $\ell_0$ whose support contains $x$ is represented by $k!$ sequences $(\ell_0,\ell_1,\dots)$. A connected graph has a spanning tree, and $n(X_{\mathsf A})\le\sum n(X_{\ell_i})$ for connected $\mathsf A$. So the sum over sets with $k+1$ elements is at most
$\Sigma_k(x)$, and $\sum_{k\ge k_0}(4\mathsf vB)^k\le2(4\mathsf vB)^{k_0}$. (ii) Some $X_{\ell_i}$ contains $x$. The summand is symmetric, so we may put this $i$ at position $0$ at the cost of a factor $k+1$. Use Lemma 1.2. ∎

### Lemma 1.4 (logarithm)

Let $\rho(\Gamma)\in\mathbb A$, $\Gamma$ in a countable set of labels, satisfy the hypothesis of Lemma 1.3 with $\varepsilon(\Gamma)=\lVert\rho(\Gamma)\rVert$. Then

```math
\sum_{\substack{\{\Gamma_1,\dots,\Gamma_k\}\\\text{disjoint supports}}}\prod_i\rho(\Gamma_i)=\exp\Big\{\sum_{k\ge0}\frac1{(k+1)!}\sum_{(\Gamma_0,\dots,\Gamma_k)}\varphi(\mathcal G)\prod_{i=0}^k\rho(\Gamma_i)\Big\}, \tag{1.3}
```

both sides converging absolutely ($\mathcal G$ is the intersection graph, only connected $\mathcal G$ contribute). If $4\mathsf vB\le\frac12$ holds for $\zeta\rho$ with a complex number $\zeta$, both sides are analytic in $\zeta$ there.

*Proof.* First let the set of labels be finite and replace $\rho$ by $\zeta\rho$. The left side is

```math
\sum_k\frac{\zeta^k}{k!}\sum_{(\Gamma_1,\dots,\Gamma_k)}\prod_i\rho(\Gamma_i)\prod_{i<i'}\big(1-1[X_{\Gamma_i}\cap X_{\Gamma_{i'}}\neq\emptyset]\big),
```

because a repeated label gives zero. Expand the product over pairs into graphs on $\{1,\dots,k\}$ and group each graph into its connected components. By the exponential formula this equals the right side as a formal power
series in $\zeta$. The left side is a polynomial, the exponent on the right converges for $|\zeta|\le1$ by Lemma 1.3(ii) summed over $x\in\Lambda$. So the identity holds at $\zeta=1$. For a countable set take finite
subsets increasing to it. The exponents converge by dominated convergence, the left sides by the bound $\sum\prod\lVert\rho(\Gamma_i)\rVert\le\prod_\Gamma(1+\lVert\rho(\Gamma)\rVert)\leq \exp(|\Lambda|B)$. ∎

### Lemma 1.5 (flags and restoration of the full logarithm)

Let $\mathcal B\subset\Lambda$ be a fixed set (the flagged sites). Suppose the labels of (1.2) are of two kinds. *Regular* polymers $\Gamma$ satisfy $X_\Gamma\cap\mathcal B=\emptyset$. *Exceptional* polymers $\Gamma$ carry a nonempty set
$\mathcal F_\Gamma=X_\Gamma\cap\mathcal B$. Let the regular activities satisfy the hypothesis of Lemma 1.3. Let $E_X$ be the sum of the terms in the exponent of (1.3), formed with regular polymers only, with $\bigcup X_{\Gamma_i}=X$. Then

```math
\sum_{\substack{\{\Gamma_i\}\text{ disjoint}\\\bigcup\mathcal F_{\Gamma_i}=\mathcal B}}\prod_iw(\Gamma_i)=e^{\sum_XE_X}\sum_{\substack{\{(X_i,\mathcal F_i)\}\text{ disjoint}\\\bigcup\mathcal F_i=\mathcal B}}\prod_iK_{X_i,\mathcal F_i}, \tag{1.4}
```

```math
K_{X,\mathcal F}=\sum\ \prod_{a}w(\Gamma_a)\ \prod_{c}\big(e^{-E_{X_c}}-1\big), \tag{1.5}
```

where the sum in (1.5) runs over pairs of a nonempty finite set $\{\Gamma_a\}$ of exceptional polymers with disjoint supports and a finite set $\{X_c\}$ of distinct regular supports, each meeting some $X_{\Gamma_a}$, such that the collection
$\{X_{\Gamma_a}\}\cup\{X_c\}$ is connected with union $X$, and $\bigcup\mathcal F_{\Gamma_a}=\mathcal F$. One has $X\cap\mathcal B=\mathcal F\neq\emptyset$.

*Proof.* Fix the exceptional members of the family on the left and let $Y$ be the union of their supports. The sum over the regular members is the sum over disjoint families of regular polymers that avoid $Y$. By Lemma 1.4 it is the exponential of the sum of those terms whose union does
not meet $Y$, that is $e^{\sum E_X}\prod_{X\cap Y\ne\emptyset}e^{-E_X}$. Expand $\prod_{X\cap Y\neq\emptyset}(1+(e^{-E_X}-1))$; this converges absolutely, since $\sum_X\lVert E_X\rVert<\infty$. Consider the labels $\{\Gamma_a\}\cup\{X_c\}$ and give a finite set of them the weight
$\prod w(\Gamma_a)\prod(e^{-E_{X_c}}-1)$ if the $X_{\Gamma_a}$ are disjoint and each $X_c$ meets some $X_{\Gamma_a}$ of the set, and zero otherwise. These two conditions can be checked separately on two sets with disjoint supports: a $\Gamma_a$ met by $X_c$ lies in the same set as $X_c$. So
(1.1) holds and Lemma 1.1 applies. A connected set of nonzero weight contains a $\Gamma_a$. Its flags are $\bigcup\mathcal F_{\Gamma_a}$, because the $X_c$ contain no flagged site. ∎

### Lemma 1.6 (decorated seeds)

Let $\mathfrak Q$ be a set of labels ("seeds") and $\mathfrak H$ a set of further labels ("attachments"), with weights $\varepsilon$. Suppose $\sum_{\ell\in\mathfrak H:\,\ell\text{ meets }X_q}\varepsilon(\ell)e^{(A+1)n(X_\ell)}\le H$ for every $q$, and $\sup_x\sum_{\ell\in\mathfrak H,x\in X_\ell}\varepsilon(\ell)|X_\ell|e^{(A+1)n(X_\ell)}\le H$. A
*decorated seed* is $\hat q=(q,\mathsf G)$ with a finite set $\mathsf G\subset\mathfrak H$ of labels meeting $X_q$, support $X_q\cup X_{\mathsf G}$ and weight $\varepsilon(q)\prod_{\mathsf G}\varepsilon(\ell)$. If at most $M$ seeds $q$ have a given site in $X_q$ and $\varepsilon(q)e^{(A+1)n(X_q)}\le\varepsilon_0$, then the
sum over $\hat q$ with $x$ in the support, with weight $e^{(A+1)n}$, is at most $M\varepsilon_0(1+H)e^{H}$.

*Proof.* Either $x\in X_q$: the sum over $\mathsf G$ is at most $e^H$. Or $x\in X_\ell$ for some $\ell\in\mathsf G$. Mark this $\ell$. The remaining attachments give $e^H$, the seeds meeting $X_\ell$ number at most $M|X_\ell|$, and the sum over $\ell\ni x$ gives $H$. ∎

### Lemma 1.7 (infinite lists)

Let $(\Omega,\mu)$ be a measure space with a complex measure of finite total variation $|\mu|$, $f_\gamma:\Omega\to\mathbb A$ measurable, $\gamma\in\mathfrak G$ countable, and $\sum_\gamma\sup_\Omega\lVert f_\gamma\rVert=\sigma<\infty$. Let $\mathfrak G_n\uparrow\mathfrak G$ be finite and $a:\Omega\to\mathbb A$ bounded. Then

```math
\int a\prod_{\gamma\in\mathfrak G}(1+f_\gamma)\,d\mu=\lim_n\int a\prod_{\gamma\in\mathfrak G_n}(1+f_\gamma)\,d\mu=\sum_{\mathsf G\subset\mathfrak G\text{ finite}}\int a\prod_{\gamma\in\mathsf G}f_\gamma\,d\mu, \tag{1.6}
```

and the last sum converges absolutely. If the $f_\gamma$, $a$ depend on a parameter and the hypothesis holds uniformly for derivatives up to order $k$, the sums may be differentiated $k$ times term by term; if they are holomorphic in a parameter, so are the sums.

*Proof.* $\sum_{\mathsf G}\prod_{\mathsf G}\lVert f_\gamma\rVert\le e^{\sigma}$ pointwise. Dominated convergence, and the theorems on uniformly convergent series. ∎

In the application every $\sup\lVert f_\gamma\rVert$ is finite because we insert cutoff functions *before* expanding (§6.2). This is the reason why the limit is so simple. The weights $w(\mathsf A)$ of a finite set $\mathsf A$ of labels do not depend on the truncation. So
the polymers, their activities and the arrays $E_X$, $K_{X,\mathcal F}$ of the truncated lists converge termwise and monotonically in the majorants to those of the infinite list.

---

## 2. A reference field with small plaquettes

The gluino reference state is defined only on gauge fields whose plaquettes are all smaller than a fixed number $\eta$. We replace a general field $U$ on a torus of dimension four by such a field, without breaking gauge covariance or lattice symmetries.

### Lemma 2.1 (repair)

For every $\eta\in(0,1)$ there are $t_{\rm rep}\in(0,\eta)$, $R_0$ and $n_0$ such that the following holds on every torus of side $n\ge n_0$. For a gauge field $U$ let $\mathcal N(U)$ be the set of links at distance at most $R_0$ from a plaquette with
$r_p(U)>t_{\rm rep}$, and

```math
\mathcal R(U)=\{U':\ U'_e=U_e\ (e\notin\mathcal N(U)),\ \ r_p(U')<\eta\text{ for all }p\}.
```

(i) $\mathcal R(U)$, as a set of configurations on $\mathcal N(U)$, is open and nonempty.

(ii) Let $\mathsf P(dU'|U)$ be Haar measure on the links of $\mathcal N(U)$, restricted to $\mathcal R(U)$ and normalized. It is measurable in $U$, and covariant under gauge transformations, translations and signed permutations of the axes: the image of $\mathsf P(\cdot|U)$ under a symmetry $T$ is $\mathsf P(\cdot|TU)$.

(iii) Decompose $\mathcal N(U)$ into classes, two links being in one class if a chain of links of $\mathcal N(U)$, consecutive ones on a common plaquette, joins them. Under $\mathsf P(\cdot|U)$ the restrictions of $U'$ to different classes are independent, and the law on a class depends only on $U$ within distance $R_0+1$ of the class.

*Proof.* (ii), (iii) follow from (i): the condition $r_p(U')<\eta$ couples only links on a common plaquette, so $\mathcal R(U)$ is a product over the classes; the definitions involve only class functions, distances and Haar measure. A plaquette without a link in $\mathcal N(U)$ has $r_p\le t_{\rm rep}<\eta$. The normalization is the Haar measure of a nonempty open set and
is a measurable function of $U$ by Fubini's theorem.

(i) Openness is clear. For nonemptiness we may use any construction, covariant or not. Let $C_0$ be a large integer. Divide each axis of the torus into intervals of length in $[C_0,2C_0]$ with endpoints at sites, at least three of them. This gives a decomposition into closed boxes with faces of dimension $0,\dots,4$.
Every link lies in the relative interior of exactly one face of dimension at least one, every plaquette lies in a box.

Call $U'$ *$\kappa$-flat* on a face $f$ if there is a function $g_f$ from the sites of $f$ to $\mathrm{SU}(2)$ with $\lVert g_f(x)U'_{xy}g_f(y)^{-1}-1\rVert\le\kappa/C_0$ on all links $xy$ of $f$.

*Good boxes.* If all plaquettes of a box have $r_p\le t_{\rm rep}$, let $g_f(x)$ be the transport from a corner to $x$ along the axes in a fixed order. Each link is then conjugate to a product of at most $CC_0$ transported plaquettes. So $U$ is $1$-flat if $CC_0^2t_{\rm rep}\le1$. We keep $U'=U$ on all faces of good boxes.

*Other faces*, in order of dimension. On faces of dimension $1$ put $U'=U$; a path is $0$-flat. Let $f$ be a face of dimension $k\in\{2,3,4\}$ that is not contained in a good box, and suppose that $U'$ is defined and $\kappa_{k-1}$-flat on all faces of $\partial f$. We claim that there is one function $g$ on the sites of $\partial f$ with
$\lVert g(x)U'_{xy}g(y)^{-1}-1\rVert\le\kappa'_k/C_0$ on all links of $\partial f$. Given $g$, continue it by $g=1$ to the interior sites of $f$ and put $U'_{xy}=g(x)^{-1}g(y)$ on the links of $f$ not in $\partial f$. Then $U'$ is $\kappa'_k$-flat on $f$.

*The claim.* Define $g$ successively on the faces $f'$ of $\partial f$ of dimension $0,1,\dots,k-1\le3$. On vertices $g=1$. Suppose $g$ is defined on $\partial f'$ with error $\kappa''/C_0$. On $f'$ look for $g=u\,g_{f'}$. On $\partial f'$ the function $u=gg_{f'}^{-1}$ is prescribed. For a link $xy$ in $\partial f'$
both $g$ and $g_{f'}$ transport with small error, so $\lVert u(x)-u(y)\rVert\le(\kappa''+\kappa_{k-1})/C_0$. If $u$ has an extension to $f'$ with $\lVert u(x)-u(y)\rVert\le\kappa'''/C_0$ on links, then $g$ has error at most $(\kappa_{k-1}+\kappa''')/C_0$ on $f'$. So the claim follows from the next statement.

*Extension.* Let $q\in\{1,2,3\}$. For each $\kappa$ there are $\kappa'''$, $C_*$ such that for $C_0\ge C_*$ every $u:\partial f'\to\mathrm{SU}(2)=S^3$, $f'$ a box of dimension $q$ with sides in $[C_0,2C_0]$, with $|u(x)-u(y)|\le\kappa/C_0$ on links, extends to $f'$ with $|u(x)-u(y)|\le\kappa'''/C_0$ on links.
For $q=1$ join the two values by a geodesic. Let $q\ge2$ and scale lengths by $C_0^{-1}$. The path metric on the boundary of a box is bounded by a constant times the Euclidean one, so $u$ is $C\kappa$-Lipschitz on the sites of $\partial f'$. Extend the four real coordinates of $u$ to the continuous boundary with the same
Lipschitz constant (McShane's formula $\inf_z\{u_i(z)+\mathrm{Lip}\cdot|x-z|\}$). Every point is within $C/C_0$ of a site, so the extension is within $C\kappa/C_0$ of $S^3$; for large $C_0$ normalize it. We obtain a $C\kappa$-Lipschitz map $\bar u:\partial f'\to S^3$ on a set of dimension $q-1\le2$. For small $\epsilon$ cover $\partial f'$ by at
most $C(\kappa/\epsilon)^{q-1}$ sets whose images lie in balls of radius $\epsilon$. The $\epsilon$-neighbourhood of the image has volume at most $C\kappa^{q-1}\epsilon^{3-(q-1)}\leq C(1+\kappa^2)\epsilon$. For small $\epsilon=\epsilon(\kappa)$ this is less than the volume of $S^3$, so the image misses a ball of radius $\epsilon$ about some $z$. Stereographic projection from $z$ is Lipschitz and bounded, with constants
depending on $\epsilon$, outside this ball, and its inverse is Lipschitz on $\mathbb R^3$. Extend the three coordinates to $f'$ by McShane's formula and apply the inverse.

*End.* After finitely many operations $U'$ is $\kappa_*$-flat on every box, with $\kappa_*$ independent of $C_0$. A plaquette then has $r_p(U')\le4\kappa_*/C_0<\eta$ for large $C_0$. Links are changed only in boxes that are not good, hence within distance $4C_0$ of a plaquette with $r_p(U)>t_{\rm rep}$. Take $R_0=4C_0$. ∎

The interior of a four-dimensional box causes no topological difficulty. The function $g$ on $\partial f$ may have a winding number, but on a lattice it can be continued by arbitrary values, and a pure gauge field is flat for every $g$.

We apply the lemma on each level with a cap $\eta=\eta_L$, fixed after $L$. On level $s$ one has $t_s<t_{\rm rep}$ for large $y$. So a coarse link $e$ with $U'_e\ne U_e$ is within $R_0+1$ of a flagged site.

**Convention 2.2.** The density of level $s$ is a function $\mathcal A_s(U)$ with values in the Fock space. For *every* $U_*\in\mathcal R(U)$ we represent it by the reference state at $U_*$. The correction arrays then depend on $(U,U_*)$, the vector $\mathcal A_s(U)$ does not. Bounds are uniform in $U_*$. When $U$ is integrated in
the next step we average over $\mathsf P(dU_*|U)$, which changes nothing. A term that reads $U_{*,e}$ contains in its support the ball of radius $R_0+2$ around $e$. If this ball has no flagged site, $U_{*,e}=U_e$.

---

## 3. The hypotheses

We write $\mathcal T(U,V)=S_{\rm cl,s+1}(V)+\alpha\sum_b\mathsf s(U_bQ_b(V)^{-1})$ for the classical action with the noise term. $Q_b$ is the predictor of the gauge block map (`ch03.tex`, `def:blockgauge`). It may depend on random choices, which are part of the variables called *tags* below.

**(P)** (`in:ch3-predictor`, companion file `predictor.md`). The minimizers in the block map are unique and real analytic on the open sets where they are used. These sets contain all $V=e^a$ with $\max|a_e|\le\epsilon_j/L$.

**(L)** (`in:ch4-linear`, companion file `linear-flow.md`). At $U=V=1$ the quadratic part of $\mathcal T$ is $\frac12\langle a,Ka\rangle+\frac\alpha2\lVert\mathsf b-Q_ra\rVert^2$ with $K=d_1^\dagger\mathsf H d_1$, $Q_rd_0u=d_0'(u|_{\rm roots})$. For given $\mathsf b$ it has a minimizer $a=\mathsf A_0\mathsf b$, unique up to $d_0u$ with $u|_{\rm roots}=0$. The minimum is $\frac12\langle\mathsf b,K'\mathsf b\rangle$, $K'=d_1'^\dagger\mathsf H'd_1'$. The kernels
of $\mathsf H,\mathsf H'$ decay exponentially with row sums at most $C_j$. In coarse units, with a rate $\kappa_j>0$ in the exponential weight, the row sums of $\nabla^i\mathsf A_0$ ($i\le3$ fine differences) are at most $C_jL^{-1-i}$, and $d_1\mathsf A_0=\Psi d_1'$ with row sums of $\Psi$ at most $C_jL^{-2}$.

**(F)** (`in:ch4-precision`, companion file `fluctuation.md`). The fluctuation form $\mathsf F$, restricted to an arbitrary set of active links near which $U$ is unflagged, satisfies $K_0^{-1}\le\mathsf F\le K_0$ and $\lVert\mathsf F\rVert_{c_0}\le K_0$ with $K_0,c_0$ depending on $j,L$ only. An entry of $\mathsf F$ or $\mathsf j$ reads links only within distance $3b$. For $1\le k\le R+2$ the derivatives of order $k$ of $\mathsf F$ and $\mathsf j$ in $U$, in directions of size at most
$t$ on the links they read, are at most $p\,t^k$ in these norms. (The old text states the bound $K_0t$ for every order. For $k=1$ this is what we use; for $k\ge2$ the power $t^k$ is needed for the second variations in `ext:ch5-cov`(iii). It holds because the rows are finite sums of products of transports with summable coefficients, so that their derivatives in unscaled directions are bounded by a power of the path length.)

**(A)** *Local form of the action.* $S_{\rm cl,s+1}(V)=\sum_XS_X(V)\,1[X\cap\mathrm{Bad}(V)=\emptyset]$ with real gauge invariant $S_X$ that read only links in $X$, and the same for $S_{\rm loop}$. Let the active links $V_e=e^{a_e}\bar V_e(U)$ satisfy $|a_e|\le2C_1t$ ($C_1$ from Lemma 4.1), let the links read below that are not active satisfy the same bound, and let all plaquettes read below have $r_p(V)\le\frac34t$,
$U$ unflagged. Then the sum of all terms of $\mathcal T$ that read an active link equals

```math
\tfrac12\lVert\mathsf La+\mathsf f\rVert^2+\sum_XT_X(a,U,V), \tag{3.1}
```

where $\mathsf L,\mathsf f$ have rows that read links within distance $b$ of their base point, $\mathsf F=\mathsf L^\dagger\mathsf L$ and $\mathsf j=\mathsf L^\dagger\mathsf f$ are the data of (F), and $|\mathsf f_r|\le C_Lt$. At $U=1$ and without frozen links the form $\frac12\lVert\mathsf La+\mathsf f\rVert^2$ is, jointly in $a$ and the logarithm of $U$, the quadratic part of $\mathcal T$ with kernels cut at distance $b$; the
cut changes row sums by at most $C_L(1+b)^Ce^{-c_Lb}$, and it is made in the factor in front of $d_1$, so that gradients vanishing at the roots stay null vectors. If $\mathrm{diam}X>b$, then $T_X$ is defined and the following bounds hold on all fields without flagged site in $X$ (no chart is used). With derivatives up to order $R+2$ in $a/t$ and in $U$ in directions of size $t$,

```math
\sup_x\sum_{X\ni x}e^{(A+3)n(X)}\,|T_X|\le p\,(t^3+t\,e^{-c_Lb}),\qquad \sup_x\sum_{X\ni x}e^{(A+3)n(X)}\big(|S_X|+|S_{{\rm loop},X}|\big)\le p\,t^2 , \tag{3.2}
```

the second one on all fields without flagged site in $X$, and at both levels $s+1$ and $s$. All $S_X$ vanish at the flat field.

**(E)** *Energy near seeds*, and **(C)** *classical comparison*, are formulated in §6.3, when the quantities have been defined. Both follow from the structure (J′) of the classical action by [rough.md](rough.md), Prop. 4 and Theorem 5.

*Prices.* Let $c_{\rm d}=c_{\rm d}(j)\in(0,1]$ be the constant of `rough.md` and

```math
\Pi_t(V)=\tfrac14c_{\rm d}\,t\sum_{p\ \rm bad}r_p(V). \tag{3.3}
```

*The norm $\lVert K\rVert$ of exceptional terms at level $s$ is always taken with the factor $e^{\mathrm{Re}\beta_s\Pi_{t_s}(U;\mathcal F)}$ in front of $K_{X,\mathcal F}(U)$, the sum over the bad plaquettes with corners in $\mathcal F$.* The set $X$ contains, with a flagged site, all corners of its bad plaquettes. So the prices of the terms of a family $\{(X_i,\mathcal F_i)\}$ with $\bigcup\mathcal F_i=\mathrm{Bad}(U)$ add up to $\Pi(U)$.

**(G)** *Gluino kernels.* There is a cap $\eta_L>0$ such that for gauge fields $W$ (fine) and $U_*$ (coarse) with all plaquettes and all $\lVert U_{*,b}-W(\text{straight path of }b)\rVert$ at most $\eta_L$, and wave factor $|z|\le c_L$:

1. The matrix $A$ of `prop:ch3-det`, built with $P=H_{s+1}(W)$, $P'=H_s(U_*)$, the column $e^{z/2}S_W$ and the graph $C_{s+1}(W)$, is invertible, and $\varLambda_z>0$ for real $z$. The functions $\log\varLambda_z$, $I_{s+1}(W)$, $I_s(U_*)$ are sums of gauge invariant local terms. The matrices $\mathsf M$, $\mathsf G'$, $C_s$, $C_{s+1}$, $H_s$, $H_{s+1}$ and the open ends $\mathsf E_h,\mathsf E_p$ are sums of terms attached
to connected read sets ("paths" $\pi$) of length $|\pi|$, covariant under gauge transformations and lattice symmetries, holomorphic in $z$. With weight $e^{c'|\pi|}$ the row and column sums are finite, bounded by constants $C_L$ independent of the volume, also after $R+2$ derivatives in the links. The open ends satisfy, with $P$ moments of the coarse distance, $\sup_i\sum_Y\le C_jL^{-3/2}$ and
$\sup_Y\sum_i\le C_jL^{5/2}$. At $W=1,U_*=1,z=0$ one has $\mathsf G'=C_s=0$ and $I_{s+1}=I_s=0$.
2. Let $W',W''$ be capped fields that differ only on links in a set $\mathsf S$. There is an operator $\mathsf Q$ on the fine Fock space with $\mathsf Qv_{s+1}(W')=v_{s+1}(W'')$ of the form $\mathsf Q=\sum_\Pi\mathsf Q_\Pi$, the sum over finite sets $\Pi$ of paths which all meet $\mathsf S$. $\mathsf Q_\Pi$ is a sum of ordered words in the operators $a_i^\dagger,a_i$ at sites on the paths of $\Pi$. All words
change the particle number by a multiple of four. The sum of the absolute values of their coefficients, with weight $h$ per letter, is at most $\prod_{\pi\in\Pi}\varepsilon_{\mathsf Q}(\pi)$, where $\sum_\pi\varepsilon_{\mathsf Q}(\pi)e^{c'|\pi|}\le C_{L,h}$ if $\pi$ runs over the paths which meet a given site. The same holds for $R+2$ derivatives in the links, with an additional factor $(1+|\Pi|)^{C}$.

*Proof of (G).* [kernels.md](../matter/kernels.md), Corollary 5.3: item 1 is Theorem 3.1 with Lemmas 3.2, 4.1, 4.2, item 2 is Theorem 5.2 (our Lemma 5.2 with the kernel bounds inserted). There a path is a pair $\pi=(X,\ell)$, where $X$ is a finite connected set of fine and coarse links and $|\pi|=\ell$ is at least the total length of $X$. A term reads only the links of $X$. By Lemma 2.2 there $X$ is covered by at most $C(1+|\pi|/(Lb))$ balls of radius $b$. "Lattice symmetries" are those that preserve the boundary signs. The clauses on $C_s,C_{s+1},I_s,I_{s+1}$ follow from

**(S)** $C_s,C_{s+1}$ and $I_s,I_{s+1}$ are built from local rows with norms at most $C'_j$, uniformly in the level ([filled states](../matter/filled-states.md), (7.1), (7.2)).

(S) holds for $C=I=0$. For the stationary graphs and scalars, which make the low orders small, it is Theorem 7.1 of [filled states](../matter/filled-states.md). Below the first level that theorem uses (G2) there, a bound of the cubic part of the classical action.

### Lemma 3.1 (the first level)

For $S_{\rm cl,N}(U)=\sum_p\frac12r_p(U)^2\,1[X_p\cap\mathrm{Bad}(U)=\emptyset]$, $X_p$ the four corners of $p$, hypothesis (A) holds without long terms: (3.2) with $p\,t^3$.

*Proof.* Locality is clear. For $V_e=e^{a_e}\bar V_e$ with $|a_e|\le 2C_1t$, the plaquette is $V_p=\exp(\mathsf r_p(a)+q_p(a))$ with $\mathsf r_p(a)=\log\bar V_p+\sum_{e\in p}\pm\mathrm{Ad}(\cdot)a_e$, transported in $\bar V$, and $q_p$ analytic, vanishing with its first derivative at $a=0,\bar V_p=1$ up to terms bilinear in $(a,\log\bar V_p)$, so $q_p=O(t^2)$ on the domain. From $r_p^2=2-2\cos|\log V_p|$ we get
$\frac12r_p^2=\frac12|\mathsf r_p|^2+O(t^3)$. The noise term $\frac\alpha2r(U_bQ_b^{-1})^2$ is treated in the same way with (P): by Lemma 4.1 the predictor is an analytic function of the finitely many links it reads near the flat field. A function that vanishes to third order in arguments of size $t$ is $O(t^3)$ together with its derivatives in directions of size $t$. ∎

---

## 4. Covariance, centre and guards

This section proves `ext:ch5-cov`. We use the tree gauge: a *slice* is given by one of the $24$ orders $\sigma_y$ of the axes for each cell. The tree of the cell consists of the paths from the root along the axes in the order $\sigma_y$. All tree links are $1$. (Paths to different sites agree as long as their coordinates agree, so this is a tree. Signed permutations map such trees to such trees.) $\bar V(U)$ is $1$ on links inside cells and $U_b$ on links that cross from the cell of $y$ to that of $y+\hat\mu$, $b=(y,y+\hat\mu)$.

### Lemma 4.1 (small chart)

There are $\rho_0=\rho_0(j)$ and $C_1=C_1(j,L)$ such that for $t$ small: if in a slice all fine plaquettes within coarse distance $\rho_0$ of a non-tree link $e$ have $r_p\le2\delta t$ and all coarse links $b$ there have $r(U_bQ_b(V)^{-1})\le2\mathsf Wt$, then $V_e=e^{a_e}\bar V_e(U)$ with $|a_e|\le C_1t$. In this region only the minimizing branch of the block map occurs.

*Proof.* Choose $\rho_0$ so that a box of radius $\rho_0$ contains the sets $\mathsf D_y,\mathsf D_{y+\hat\mu}$ and the lines of the block map for the links in question. In the axial gauge at a root the links of the box satisfy $|\log V_e|\le C_Lt$, since each is a product of at most $C_L$ transported plaquettes. For small $t$ this is below $\epsilon_j/L$. By (P) the frames and $Q_b$ are analytic in these logarithms and equal to $1$ at the flat field, so $r(Q_b)\le C_Lt$ in this gauge. If $e$ lies
in a cell, the tree path to $e$, $e$, and the tree path back form a closed path in the cell with holonomy $V_e$, so $r(V_e)\le C_Lt$. If $e$ crosses from $y$ to $y+\hat\mu$, then $V_e$ is the transport $V(\pi_e)$ along the tree, $e$, and the tree, from root to root. In the axial gauge $r(V(\pi_e))\le C_Lt$, hence $r(V(\pi_e)Q_b^{-1})\le C_Lt$, and this quantity is gauge invariant.
With the hypothesis on $U_bQ_b^{-1}$ the claim follows. All constants refer to finitely many shapes at fixed $L$. ∎

**Windows.** Let $\mathfrak a$ be a set of active links near which $U$ is unflagged. For $e\in\mathfrak a$ let $O_e$ be the set of active links at distance at most $b$ from $e$, let $\mathsf W_0$ have as $e$-th column the $e$-th column of $(\mathsf F_{O_e})^{-1}$ continued by zero, and

```math
\mathsf C=\tfrac12(\mathsf W_0+\mathsf W_0^{\mathsf T}),\qquad \mathsf e=\mathsf F\mathsf C-1,\qquad \bar a=-\mathsf C\mathsf j . \tag{4.1}
```

$\mathsf C_{ee'}=0$ if $d(e,e')>b$. All entries of $\mathsf F,\mathsf C,\mathsf e,\bar a$ read $U$, the position of the active set and the frozen links only within distance $10b$ of their arguments.

### Proposition 4.2 (covariance and centre; `ext:ch5-cov`(i))

There are $c_L,C_L>0$ such that for $y\ge y_0$:

(i) $(2K_0)^{-1}\le\mathsf C\le2K_0$, the same bounds hold for every principal submatrix, $\lVert\mathsf C\rVert_{c_L}\le C_L$ and $\lVert\mathsf e\rVert_{c_L}\le C_Le^{-c_Lb}$, $|\bar a_e|\le C_Lt$.

(ii) For $1\le k\le R+2$ and directions $|\xi_e|\le t(1+d(o,e))^P$,
$|\partial^k\mathsf C_{ee'}|\le p\,t^k\,(1+d(o,e))^{kP}e^{-c_Ld(e,e')}$ and $|\partial^k\bar a_e|\le p\,t^k\,(1+d(o,e))^{kP}$.

(iii) $\mathsf C^{-1}-\mathsf F=\sum_{n\ge1}(-\mathsf e)^n\mathsf F$ and

```math
\log\det\mathsf C=-\log\det\mathsf F-\sum_{n\ge1}\frac{(-1)^n}n\mathrm{Tr}\,\mathsf e^n,\qquad
\log\det\mathsf F=\sum_e\mathrm{tr}(\log\mathsf F_{O_e})_{ee}-\sum_{n\ge1}(-1)^n\int_0^\infty\mathrm{Tr}(\mathsf W_u\mathsf e_u^n)\,du , \tag{4.2}
```

with $\mathsf W_u$, $\mathsf e_u=(\mathsf F+u)\mathsf W_u-1$ formed from $(\mathsf F_{O_e}+u)^{-1}$. Written as sums over chains of matrix entries, the terms of $\mathsf C^{-1}-\mathsf F$, of $\mathrm{Tr}\,\mathsf e^n$ and of the last sum in (4.2) whose read set contains a given site add up, with weight $e^{An(X)}$ and with $R+2$ derivatives, to at most $C_L(1+b)^{C}e^{-c_Lb}$.

*Proof.* (i), and the identities in (iii), are Theorem `thm:fluct` of `ch04.tex`, which is proved there from (F); $\lVert\mathsf e\rVert\le\frac12$ for large $b$. The bound of $\bar a$ follows from $|\mathsf f_r|\le C_Lt$, $\mathsf j=\mathsf L^\dagger\mathsf f$ and the row sums.

(ii) An entry $\mathsf F_{ee'}$ or $\mathsf j_e$ reads $U$ within distance $3b$ of $e$. There $|\xi|\le t(1+3b)^P(1+d(o,e))^P$. By multilinearity and (F), $\lVert\partial^k\mathsf F\rVert$ restricted to rows near $e$ is at most $p\,t^k(1+d(o,e))^{kP}$. Differentiate $(\mathsf F_{O_e})^{-1}$ by $\partial\mathsf F^{-1}=-\mathsf F^{-1}(\partial\mathsf F)\mathsf F^{-1}$. The result is a finite sum of products of
at most $R+3$ inverses and derivatives of $\mathsf F$. The factors decay exponentially, and $1+d(o,e'')\le(1+d(o,e))(1+d(e,e''))$ moves the weights to $e$ at the cost of a power of the distances, which is paid by part of the decay. The same applies to $\bar a=-\mathsf C\mathsf j$.

(iii) A chain $\mathsf e_{e_0e_1}\cdots\mathsf e_{e_{n-1}e_n}\mathsf F_{e_ne_{n+1}}$ has consecutive distances at most $3b$ and reads balls of radius $10b$ about its points. So its read set has $n(X)\le C(n+1)$. The sum over chains with $e_0$ fixed is at most $K_0(C_Le^{-c_Lb})^n$, and the number of possible $e_0$ for a given site is at most $C_L(1+b)^4(n+1)^4$. For large $b$ the factor $e^{AC}C_Le^{-c_Lb}$ is at most $e^{-c_Lb/2}\leq \frac14$, and the sum over $n\ge1$ converges. The integral over $u$ converges
since $\lVert\mathsf W_u\rVert,\lVert\mathsf e_u\rVert\le C_L(1+u)^{-1}$. A derivative acts on at most $R+2$ of the $n+1$ factors. ∎

### Lemma 4.3 (the centre at small coarse fields)

Let all links within distance $30b$ of a coarse site $o'$ be active and $U$ unflagged there. In the axial gauge of $U$ at $o'$ write $U=e^{\mathsf b}$, $|\mathsf b_b|\le C(1+d(o',b))t'$. Let $\mathsf A_{\rm tr}\mathsf b=\mathsf A_0\mathsf b+d_0u$, $u|_{\rm roots}=0$, be the minimizer of (L) in the slice. Then for fine links $e$ within distance $10b$ of $o'$

```math
\Big|\log\big(e^{\bar a_e(U)}\bar V_e(U)\big)-(\mathsf A_{\rm tr}\mathsf b)_e\Big|\le p\,(t^2+t\,e^{-c_Lb}),\qquad |(\mathsf A_{\rm tr}\xi)_e|\le C_j\sup_{b'}|\xi_{b'}|e^{-\kappa_jd(e,b')/2}. \tag{4.3}
```

*Proof.* Let $U_\theta=e^{\theta\mathsf b}$, $0\le\theta\le1$, on the ball of radius $30b$; nothing outside is read. The plaquettes have logarithms $\theta d_1'\mathsf b+O((1+b)^2t'^2)$, and $d_1'\mathsf b=\log U_p+O((1+b)^2t'^2)$. So $U_\theta$ satisfies the small field condition of (F) with $2t'$ in place of $t'$, which changes constants only. At $\theta=0$ the logarithm in (4.3) is zero. By Proposition 4.2(ii), with directions of size $(1+b)Ct$,
its second derivative in $\theta$ is at most $p\,t^2$. So it equals its first derivative at $U=1$ up to $p\,t^2$. The derivative of $\bar V$ at $U=1$ is $\mathsf b$ on crossing links and $0$ inside cells. Since $\mathsf j=0$ at $U=1$, the derivative of $\bar a=-\mathsf C\mathsf j$ is $-\mathsf C\,\partial\mathsf j$, which is $-\mathsf F^{-1}\partial\mathsf j$ up to $p\,te^{-c_Lb}$ by Proposition 4.2(i).
Now $a=-\mathsf F^{-1}\partial\mathsf j$ minimizes the quadratic form of (A) at the flat field in the slice, and $a+\partial\bar V$ is the logarithm of the fine field to first order. By (A) this form is the quadratic part of $\mathcal T$ up to a cut which costs $C_L(1+b)^Ce^{-c_Lb}$; by the lower bound in (F) the minimizers differ by at most $p\,te^{-c_Lb}$. The minimizer of the quadratic part of $\mathcal T$ in the slice is $\mathsf A_{\rm tr}\mathsf b$.

For the second claim: $u(x)$ is minus the sum of $\mathsf A_0\xi$ along the tree path from the root to $x$, which has at most $2L$ links. Each term is at most $C_jL^{-1}\sup|\xi_{b'}|e^{-\kappa_jd/2}$ by (L). ∎

### Proposition 4.4 (guards; `ext:ch5-cov`(ii))

Choose $\mathsf W=\mathsf W(j)$ large, then $L\ge L(j)$. There is $c_L>0$ such that for $y\ge y_0$: let $q$ be a fine plaquette or a coarse link, let all links within $30b$ of $q$ be active and $U$ unflagged there. Let $V_e=e^{\bar a_e+gZ_e}\bar V_e$ with $|Z_e|\le c_LS$ for all $e$ within distance $\rho_0$ of $q$. Then $r_q(V)\le\delta t$ for a plaquette, $r(U_qQ_q(V)^{-1})\le\mathsf Wt$ for a coarse link, and
$|a_e|\le C_1t$ on these links.

*Proof.* Let $Z=0$ first, $V^{\rm st}=e^{\bar a}\bar V$, and use the gauge of Lemma 4.3 at a site next to $q$. On the links read by $q$, $\log V^{\rm st}=\mathsf A_{\rm tr}\mathsf b+O(p\,t^2)$. A plaquette of $V^{\rm st}$ has logarithm $d_1\mathsf A_{\rm tr}\mathsf b+O(p\,t^2)=\Psi d_1'\mathsf b+O(pt^2)$, since $d_1d_0=0$. By (L) it is at most $C_jL^{-2}t'+p\,t^2\le2C_jL^{-2}t+p\,t^2$. For $L\ge L(j)$ and large $y$ this is at most $\frac12\delta t$. For a coarse link,
$\log(U_qQ_q(V^{\rm st})^{-1})=\mathsf b_q-(Q_r\mathsf A_0\mathsf b)_q+O(p\,t^2)$; the gradient $d_0u$ with $u=0$ at roots does not contribute. Differentiating the minimum $\frac12\langle\mathsf b,K'\mathsf b\rangle$ with respect to $\mathsf b$ gives $\alpha(\mathsf b-Q_r\mathsf A_0\mathsf b)=K'\mathsf b=d_1'^\dagger\mathsf H'd_1'\mathsf b$, which is at most $C_jt'+p\,t^2$. Choose $\mathsf W\ge8C_j/\alpha$. Then the discrepancy is at most $\frac12\mathsf Wt$.
Now switch on $Z$. The links change by at most $gc_LS=c_Lt$. The functions $r_q$, $r(UQ^{-1})$ of the finitely many links are Lipschitz with constants $C_L$. Choose $c_L$ small. The last claim follows from Lemma 4.1. ∎

### Proposition 4.5 (variations of the fine field; `ext:ch5-cov`(iii))

Let $X$ be a fine support with anchor $o$, let all links within $30b$ of $X$ be active and $U$ unflagged there, $o'$ the parent of $o$. Let $\xi$ be an output direction, $|\xi_{b'}|\le t'(1+d(o',b'))^P$. At fixed $Z$ and with the axial gauge at $o'$, the first variation $\eta_e=(\partial_\xi V_e)V_e^{-1}$ satisfies for $e$ in $X$

```math
|\eta_e|\le t\,(1+d(o,e))^P\big\{C_j+p\,t\,(1+n(X))^{C}(1+|Z|)^{C}\big\}, \tag{4.4}
```

$d(o,e)$ in fine units, $|Z|$ the maximum over the links near $e$. Variations of order $2\le k\le R$ satisfy the bound with the second term only.

*Proof.* At $U=1$, $Z=0$ the first variation is $\mathsf A_{\rm tr}\xi$ up to $p\,te^{-c_Lb}$ times the weight, by the proof of Lemma 4.3. By (4.3) and $1+d(o',b')\le(1+d(o',e))(1+d(e,b'))$,

```math
|(\mathsf A_{\rm tr}\xi)_e|\le C_jt'\sup_{b'}(1+d(o',b'))^Pe^{-\kappa_jd(e,b')/2}\le C_jt\,(1+d(o,e)/L)^P\le C_jt\,(1+d(o,e))^P .
```

Going from $U=1$ to $U$ along $U_\theta$, and from $0$ to $Z$, costs second variations: one in the direction $\xi$ and one of size at most $C(1+d(o',\cdot))t$, respectively $g|Z|\le t(1+|Z|)$. By Proposition 4.2(ii), and since $e^{a}\bar V$ is an analytic function of $a$ and $U$, they are at most $p\,t^2$ times powers of $1+|Z|$ and of $1+d(o',e)\le C(1+b)(1+n(X))$. A variation of order $k\ge2$ is at most $p\,t^k\le p\,t^2$ times such powers for the same reason. ∎

---

## 5. Gluino words

*Slots.* At each level take formal anticommuting letters $\psi^+_i,\psi^-_i$, $i$ a full index (site, spin, colour). For a capped field $W$ with projection $H=H(W)$ let $\mathrm{ev}_W(\psi^+_i)=a^\dagger((1-H)e_i)$, $\mathrm{ev}_W(\psi_i^-)=a(He_i)$. Since $\langle He_i,(1-H)e_k\rangle=0$, all these operators
anticommute and have square zero. So $\mathrm{ev}_W$ is a homomorphism from the exterior algebra in the $\psi$ into the operators. $\mathbb A$ is the even part of the exterior algebra of the coarse letters, tensored with the functions of the remaining parameters, with the norm $\sum_I h^{|I|}|\cdot|$. It is a commutative Banach algebra.

### Lemma 5.1 (transport of words)

Let $W,U_*$ be as in (G), $S$ the column built with $W$ and wave factor $z$, $B=1+C_{s+1}(W)$, $P=H_{s+1}(W)$, $P'=H_s(U_*)$. Let $w=c_1c_2\cdots c_d$ be an ordered word in letters $c_k=a^\dagger(x_k)$ or $a(y_k)$ on the fine lattice. Then

```math
\mathcal C_S\,w\,v_{s+1}(W)=e^{I_s(U_*)-I_{s+1}(W)+\log\varLambda_z}\ \mathrm{ev}_{U_*}\big[e^{D_z}\,\mathcal W(w)\big]\,v_s(U_*),\qquad D_z=\sum_{Y,Y'}(\mathsf G'-C_s)_{YY'}\psi_Y^+\psi^-_{Y'}, \tag{5.1}
```

```math
\mathcal W(w)=\sum_{\mathcal M}\mathrm{sgn}(\mathcal M)\prod_{(k<l)\in\mathcal M}\langle c_kc_l\rangle\ \prod_{k\notin\mathcal M}c_k', \tag{5.2}
```

where $\mathcal M$ runs over the partial pairings, $\langle a^\dagger(x)a(y)\rangle=y^\dagger\mathsf Mx$, $\langle a(y)a^\dagger(x)\rangle=y^\dagger(1-\mathsf M)x$, other contractions vanish, $a^\dagger(x)'=\sum_Y(\mathsf E_p^\dagger x)_Y\psi_Y^+$, $a(y)'=\sum_Y\overline{(\mathsf E_h^\dagger y)_Y}\,\psi^-_Y$, and the product over $k\notin\mathcal M$ is in the order of the word. For complex $z$ the
matrices are the holomorphic continuations of those for real $z$. No scalar product $\langle\Omega_+,\cdot\rangle$ is divided out.

*Proof.* Let first $z$ be real. By `prop:ch3-det` and the rule after it, $\mathcal C_Sw(\bigwedge B)\Psi_P$ equals $\varLambda$ times the sum over pairings, with the open letters replaced by $a^\dagger(\mathsf TA_Fx)$, $a(\mathsf E_h^\dagger y)$, applied to $\bigwedge(1+\mathsf G')\Psi_{P'}$. We recall the induction. Take the last letter $c_d$. If $c_d=a^\dagger(x)$, split $x=\mathsf Mx+(1-\mathsf M)x$. The first part kills the state, the second is moved to the coarse side by `lem:ch3-rect`, after it has been
anticommuted to the left through $c_{d-1},\dots,c_1$. The anticommutators give the contractions $y_k^\dagger(1-\mathsf M)x$ with the annihilators to the left, with the signs of (5.2). For $c_d=a(y)$ split $y=\mathsf M^\dagger y+(1-\mathsf M^\dagger)y$; the part $(1-\mathsf M^\dagger)y$ is orthogonal to $B\,\mathrm{ran}P$ and kills the state; the anticommutators give $y^\dagger\mathsf Mx_k$. Induction on $d$ gives (5.2).
Since $\mathsf TA_Fx\in\ker P'$ and $\mathsf E_h^\dagger y\in\mathrm{ran}P'$, the outgoing letters are $\mathrm{ev}_{U_*}$ of the $c_k'$. Next, $\mathsf G'$ and $C_s$ map $\mathrm{ran}P'$ to $\ker P'$. So $1+\mathsf G'=(1+\mathsf G'-C_s)(1+C_s)$, and $\bigwedge(1+\mathsf N)=e^{d\Gamma(\mathsf N)}$ for $\mathsf N=\mathsf G'-C_s$, $\mathsf N^2=0$, with
$d\Gamma(\mathsf N)=\sum\mathsf N_{YY'}a^\dagger_Ya_{Y'}=\mathrm{ev}_{U_*}(D_z)$. This is even in anticommuting letters and commutes with the other outgoing letters. Insert $v_{s+1}(W)=e^{-I_{s+1}(W)}(\bigwedge B)\Psi_P$ and $v_s(U_*)=e^{-I_s(U_*)}\bigwedge(1+C_s)\Psi_{P'}$.

For complex $z$: $\mathcal C_{\zeta S}$ is by definition a polynomial in $\zeta=e^{z/2}$, and so is the left side of (5.1). The right side is holomorphic for $|z|\le c_L$ by (G). Both agree for real $z$. ∎

**Lines and signs.** Insert in (5.2) the expansions of the kernels into paths. A *line* is a triple $(k,l,\pi)$ with a path of the kernel $\mathsf M$ or $1-\mathsf M$, or $(k,Y,\pi)$ with a path of an open end; for a letter $\mathrm{ev}_{V_*}(\psi_i)$ the path of its projection is included in $\pi$. The support of a line contains its path and both end points. Suppose $w$ is a product of even words $w_1w_2\cdots$, each with a
support containing its letters. For a set of words and lines call it *valid* if every letter of every word is the end of exactly one line and every line has its fine ends at letters of the set. Validity is checked separately on two sets with disjoint supports, because a line and a word that share a letter have intersecting supports. For a union of two valid sets with disjoint supports the term of (5.2) is the product of the two terms: the words are even, so
in the exterior algebra one may move all words of the first set to the left of those of the second without a sign, and no line joins the two sets. The product of open letters of a valid set is even, since every pairing removes two letters. A contraction removes one creator and one annihilator, an open line keeps the type of its letter. So the difference of the numbers of $\psi^+$ and $\psi^-$ is preserved.

**Cost of the lines.** Let the word contain at most $\kappa_0$ letters with the same type and coordinate $i$. The sum over all $\mathcal M$ and lines of the absolute values, with weight $h^{-1}$ per incoming and $h$ per outgoing letter and with weight $e^{c'|\pi|/2}$ and $P$ moments per line, is at most

```math
\Big(C_jL^{-3/2}+2\sqrt{\kappa_0C_L}/h\Big)^{d}. \tag{5.3}
```

Indeed an open letter costs $C_jL^{-3/2}$ by (G). In a pair call the letter with smaller position the sender, the other one the acceptor. The sender chooses a partner coordinate and a path; the sum is at most $C_L$ by the row sums, times $\kappa_0$ letters per coordinate. Give the acceptor the factor $u$ and the sender $u^{-1}$, $u=\sqrt{\kappa_0C_L}/h$. The pair has the factor $h^{-2}$. If we drop the condition that
senders and acceptors match, each letter has the three possibilities *open*, *sender*, *acceptor* with total cost as in (5.3). No factorial of $d$ occurs. We also see that *a word with a choice of possibility for each letter*, a **decorated word**, is a label by itself: a valid set of words and lines is the same as a set of decorated words with a matching condition, and dropping the condition gives a majorant of product form.

### Lemma 5.2 (change of the reference state)

(i) For an orthogonal projection $P$ commuting with $\jmath$ let $B^\dagger(P)=\frac12\sum(P\mathcal J)_{ik}a_i^\dagger a_k^\dagger$, $\mathsf K(P)=\frac\pi2(B^\dagger(P)-B^\dagger(P)^*)$, $\mathsf D(P)=\mathsf K(P)-\frac12\mathsf K(1)$. Then $e^{\mathsf K(P)}|\emptyset\rangle=\Psi_P$ up to the common sign convention of the paired bases, and $\mathsf Q_{10}=e^{\mathsf D(P_1)}e^{-\mathsf D(P_0)}$ satisfies $\mathsf Q_{10}\Psi_{P_0}=\Psi_{P_1}$ for any two such projections, whatever their ranks and angle.

(ii) If $\mathrm{rank}P_0\equiv\mathrm{rank}P_1$ mod $4$, then also $(\mathcal P_4\mathsf Q_{10})\Psi_{P_0}=\Psi_{P_1}$, where $\mathcal P_4$ keeps the words that change the particle number by a multiple of four.

(iii) (G) item 2 holds.

*Proof.* The congruence of the ranks in (ii) holds for the reference projections in capped fields: [filter.md](../matter/filter.md), Proposition 4, together with the index theorem of the article. (i) In a paired basis $(u,-\jmath u)$ of $\mathrm{ran}P$ the operator $B^\dagger(P)$ is, with a sign that depends only on the convention for $\mathcal J$, the sum of the pair creators $a_1^\dagger a_2^\dagger$. On one pair $\frac\pi2(a_1^\dagger a_2^\dagger-a_2a_1)$ rotates $|\emptyset\rangle$ into $|12\rangle$ by the angle $\frac\pi2$, so its exponential maps $|\emptyset\rangle$ to $|12\rangle$. Different pairs commute. (If the sign is negative, replace $\mathcal J$ by $-\mathcal J$ in $B^\dagger$.)
$\mathsf K(1)=\mathsf K(P)+\mathsf K(1-P)$ with commuting summands, because the two are built from orthogonal sets of pairs. So $e^{\mathsf D(P)}e^{\mathsf K(1)/2}|\emptyset\rangle=e^{\mathsf K(P)}|\emptyset\rangle=\Psi_P$, hence $e^{-\mathsf D(P_0)}\Psi_{P_0}=e^{\mathsf K(1)/2}|\emptyset\rangle$ for every $P_0$.

(ii) $\Psi_{P_0}$ and $\Psi_{P_1}$ are eigenvectors of the particle number $N$ with eigenvalues congruent mod $4$. $\mathcal P_4\mathsf Q=\frac14\sum_{k=0}^3e^{i\pi kN/2}\mathsf Qe^{-i\pi kN/2}$, and the phases cancel on $\Psi_{P_0}$.

(iii) Let $P_0,P_1$ be the projections at $W',W''$. Their kernels are sums over paths, and paths that do not meet $\mathsf S$ give equal terms. $\mathsf Q(\theta)=e^{\theta\mathsf D(P_1)}e^{-\theta\mathsf D(P_0)}$ satisfies

```math
\dot{\mathsf Q}(\theta)=\mathsf G(\theta)\mathsf Q(\theta),\qquad \mathsf G(\theta)=e^{\theta\mathsf D(P_1)}\big(\mathsf D(P_1)-\mathsf D(P_0)\big)e^{-\theta\mathsf D(P_1)},\qquad \mathsf Q(0)=1 . \tag{5.4}
```

The commutator of $\mathsf D(P_1)$ with a letter is a linear combination of letters whose matrix has bounded weighted row and column sums. So conjugation by $e^{\theta\mathsf D(P_1)}$ is, by its exponential series, a linear map of letters with a kernel of the same type; its terms are chains of paths, connected and starting at the letter. Therefore $\mathsf G(\theta)=\sum_\pi\mathsf G_\pi(\theta)$ with even quadratic $\mathsf G_\pi$, every $\pi$ connected and meeting $\mathsf S$,
and with $x_\pi=\sup_\theta\lVert\mathsf G_\pi(\theta)\rVert_h$ the sum of $x_\pi e^{c'|\pi|}$ over the $\pi$ through a given site is at most $C_Lh^2$. Expand the time ordered exponential and collect the terms by the set $\Pi$ of paths which occur:

```math
\mathsf Q=\sum_\Pi\mathsf Q_\Pi,\quad \mathsf Q_\Pi=\sum_k\sum_{\{\pi_1,\dots,\pi_k\}=\Pi}\int_{1>\theta_1>\dots>\theta_k>0}\mathsf G_{\pi_1}(\theta_1)\cdots\mathsf G_{\pi_k}(\theta_k)\,d\theta,\quad \lVert\mathsf Q_\Pi\rVert_h\le\sum_k\frac1{k!}\sum_{\{\pi_i\}=\Pi}\prod x_{\pi_i}=\prod_{\pi\in\Pi}(e^{x_\pi}-1). \tag{5.5}
```

This is the bound with $\varepsilon_{\mathsf Q}(\pi)=e^{x_\pi}-1$. A derivative in the links acts on one of $k$ factors; the factors $k$ are absorbed by $(1+|\Pi|)^{C}$ and by a change of constants, since $\sum_k(1+k)^Cx^k/k!\le C(1+x)^Ce^x$. For the dressed vectors $v=e^{-I}e^{d\Gamma(C)}\Psi_P$ use

```math
e^{I(W')-I(W'')}\ \big[e^{d\Gamma(C'')}\mathsf Q_{10}e^{-d\Gamma(C'')}\big]\ \big[e^{d\Gamma(C'')}e^{-d\Gamma(C')}\big].
```

The first bracket is (5.5) with conjugated letters. The second is again of the form (5.4) with $d\Gamma$ in place of $\mathsf D$. The scalar is a product of $1+(e^{\tau_\pi}-1)$ over paths which meet $\mathsf S$. All words in $d\Gamma$ conserve the particle number. At all levels the ranks for capped fields are congruent to $\mathrm{rank}P_+$ modulo four by `prop:ch4-curved`(ii), so (ii) applies and we apply $\mathcal P_4$ to each $\mathsf Q_\Pi$; it does not increase the norm. ∎

**Several regions.** Let $W,V'$ be capped fields and let the links on which they differ fall into classes $\mathsf S_1,\dots,\mathsf S_k$, two links being in one class if a chain of such links, consecutive ones on a common plaquette, joins them. Replace the values of $W$ by those of $V'$ on one class after the other. A plaquette contains links of at most one class. So each plaquette of an intermediate field is a plaquette of $W$ or of $V'$, and all intermediate fields are capped. The order is given by the minima, over each class, of independent uniform
variables $\omega_e\in[0,1]$, one for each link (*priorities*). Then

```math
v(V')=\mathsf Q^{(k)}\cdots\mathsf Q^{(1)}v(W). \tag{5.6}
```

A path of $\mathsf Q^{(i)}$ that reads a link of another class $\mathsf S_{i'}$ sees the old or the new value according to the priorities of both classes. If it reads no link of $\mathsf S_{i'}$, it does not depend on that class.

**Reduction.** Bring a product of the words of (5.6) into the standard form: a sum of products of distinct letters $a_i^\dagger,a_i$, at each coordinate in the order $a_i^\dagger a_i$. This uses $a_i^2=0$ and $a_ia_i^\dagger=1-a_i^\dagger a_i$ at equal coordinates and signs at different coordinates. It costs at most a factor $2$ per letter. For two products of even words with disjoint coordinates the reduction of the product is the product of the reductions. After it each type and coordinate
occurs once. Together with a word in projected letters $\mathrm{ev}(\psi_i)$, in which each letter also occurs at most once, (5.3) holds with $\kappa_0=2$.

### Lemma 5.3 (change of the column)

Let $S,S':F\to G$ be real matrices which act as the identity on spin, $\delta=S'-S$. With the letters $X_i$ of `eq:ch3-X` on both lattices put $\mathsf L(\mathsf u)=\sum_{k,i}\delta_{ki}X_k^\dagger\,\mathsf u\,X_i$ for a linear map $\mathsf u:\bigwedge F\to\bigwedge G$. Then

```math
\mathcal C_{S'}=\sum_{n\ge0}\frac1{n!}\mathsf L^n(\mathcal C_S)=\sum_{\mathsf Y}\Big(\prod_{(k,i)\in\mathsf Y}\delta_{ki}\Big)X_{k_n}^\dagger\cdots X_{k_1}^\dagger\ \mathcal C_S\ X_{i_1}\cdots X_{i_n}, \tag{5.7}
```

a finite sum over the sets $\mathsf Y=\{(k_1,i_1),\dots,(k_n,i_n)\}$ of index pairs.

*Proof.* By definition $\Phi(\mathcal C_{S'}v;\eta)=\Phi(v;S^T\eta+\delta^T\eta)$. By Taylor's formula for polynomials in anticommuting variables this is $\exp\big(\sum_{k,i}\delta_{ki}\eta_k\partial_{\xi_i}\big)\Phi(v;\xi)$ at $\xi=S^T\eta$; the operators $\eta_k\partial_{\xi_i}$ are even and commute. For a vector $v$ the left derivative is $\partial_{\xi_i}\Phi(v;\xi)=\Phi(X_iv;-\xi)$: moving $X_i$ to the right through the $m-1$ other letters of a term of degree $m$ gives $(-1)^{m-1}$. Further $\Phi(X_k^\dagger u;\eta)=\Phi(u;\eta)\eta_k=\eta_k\Phi(u;-\eta)$, from the proof of
`prop:ch3-map`. So $\eta_k\partial_{\xi_i}\Phi(v;\xi)|_{\xi=S^T\eta}=\eta_k\Phi(\mathcal C_SX_iv;-\eta)=\Phi(X_k^\dagger\mathcal C_SX_iv;\eta)$. For $n=2$, $\eta_{k_1}\partial_{i_1}\eta_{k_2}\partial_{i_2}\Phi(v;\xi)=\eta_{k_1}\eta_{k_2}\Phi(X_{i_1}X_{i_2}v;\xi)$ and $\Phi(X^\dagger_{k_2}X_{k_1}^\dagger u;\eta)=\Phi(u;\eta)\eta_{k_1}\eta_{k_2}=\eta_{k_1}\eta_{k_2}\Phi(u;\eta)$; the general case is the same induction, each new pair giving two signs $(-1)^{n-1}$ that cancel. This is
$\mathsf L^n$. A pair that occurs twice gives zero, since $X_i^2=0$, and exchanging two pairs changes the sign twice. So the $n!$ orders of a set give equal terms. ∎

Each pair is an even word (one coarse and one fine letter of the same chirality), and it conserves the particle number. The coarse letters stand to the left of the transported word of Lemma 5.1. To write them in the letters $\mathrm{ev}_{U_*}$, apply Lemma 5.1 a second time, on the coarse lattice, with the identity as column and the state $v_s(U_*)$ on both sides. There $A(u,w)=(1+C_s)u+w$ on $\mathrm{ran}P'\oplus\ker P'$, so $\varLambda=1$, $\mathsf G'=C_s$, and all kernels are built from $P'$ and $C_s$, with
bounded row sums. Signs, validity, multiplicativity and (5.3) are as before, now with $\kappa_0=3$.

---

## 6. The exact form of one step

### 6.1 The integral

Fix $U$ and $U_*\in\mathcal R(U)$. The input density is

```math
\mathcal A_{s+1}(V)=e^{u_{s+1}-\beta S_{\rm cl,s+1}(V)-S_{\rm loop,s+1}(V)}\ \mathrm{ev}_{V_*}\big[e^{E(V,V_*)}\mathcal P(K)(V,V_*)\big]\,v_{s+1}(V_*)\qquad(V_*\in\mathcal R(V)), \tag{6.1}
```

and the step is $\mathcal A'(U)=\int dV\sum_\tau p(\tau|V)k_\tau(V,U)\,\mathcal C_{S_V}\mathcal A_{s+1}(V)$, `eq:ch3-step` with the column of the fine field itself, multiplied by the wave factor $e^{z/2}$, and $k_\tau=\prod_bz_\beta^{-1}e^{-\alpha\beta\mathsf s(U_bQ_b^{-1})}$. For $\beta$ in (0.1), $z_\beta\ne0$: $z_\beta$ is a one-dimensional Laplace integral with $|\partial_\beta z_\beta|\le C\beta^{-1}|z_{\mathrm{Re}\beta}|$ on the segment from $\mathrm{Re}\beta$ to $\beta$, so $|z_\beta/z_{\mathrm{Re}\beta}-1|\le C|\mathrm{Im}\beta|/\mathrm{Re}\beta<\frac12$.

The integrand, with $V_*$ transformed together with $V$, is invariant under fine gauge transformations that are $1$ at all roots. By `lem:ch3-tree` we may put the tree links of any slice $\sigma=(\sigma_y)$ equal to $1$. We average over $\sigma$. The *tags* are: the $\sigma_y$, independent and uniform; the priorities $\omega_e$; the choices $\tau$ with law $p(\tau|V)$; and $V_*$ with law $\mathsf P(\cdot|V)$ of Lemma 2.1.

**The reference column.** The column $S_V$ is defined for every $V$ and has finite range. For the reference states we need a capped field. In the slice let $\mathsf u_e=1$ on links inside cells and $\mathsf u_e=(U_*)_b$ on links crossing from the cell of $y$ to that of $y+\hat\mu$. Let $\chi_0$ be smooth, $\chi_0(v)=1$ for $v\le1$, $\chi_0(v)=0$ for $v\geq4$, and $d_0=\eta_L/(20L)$. Put

```math
W_e=\exp\big\{\chi_0\big(\lVert V_e\mathsf u_e^{-1}-1\rVert^2/d_0^2\big)\log(V_e\mathsf u_e^{-1})\big\}\,\mathsf u_e . \tag{6.2}
```

Then $W$ is a smooth function of $V$ and $\mathsf u$, $\lVert W_e-\mathsf u_e\rVert\le3d_0$ always, and $W_e=V_e$ if $\lVert V_e\mathsf u_e^{-1}-1\rVert\le d_0$. The plaquettes of $\mathsf u$ are $1$ or plaquettes of $U_*$. So those of $W$ are at most $\eta_{\rm rep}+12d_0$, and $\lVert W(\text{straight path of }b)-U_{*,b}\rVert\le3Ld_0$. If the repair cap is $\eta_{\rm rep}\le\eta_L/3$, $(W,U_*)$ is capped as required in (G), for *all* $V$ and $U$. $W$ is covariant under coarse gauge transformations, and after the average over the slices under the lattice symmetries. We write $\mathcal C_{S_V}$ by (5.7) in terms of $\mathcal C_{S_W}$. A row of $S_V-S_W$ is a sum over the paths of the column that read a link with $V_e\ne W_e$.

In the old text the column of the step itself is built with a repaired field. We do not do this. With $S_V$ the step contains no random choice except $\tau$, and it has finite range. The slices, the repaired fields $U_*,V_*$, $W$ and the priorities occur only in the *representation* of the result. This is needed for Theorem 10.1.

### 6.2 Tests, seeds, and cutoffs before the expansion

Let $\theta:[0,\infty)\to[0,1]$ be smooth, $\theta=1$ on $[0,1]$ and $\theta=0$ on $[2,\infty)$. For a fine plaquette $q$ let $\theta_q=\theta(r_q(V)/\delta t)$. For a coarse link $q$ let $\theta_q=\theta(r(U_qQ_q(V,\tau)^{-1})/\mathsf Wt)$. As $2\delta t=\frac t2$, $\theta_q\ne0$ implies that the plaquette $q$ is good. Each test is assigned to a coarse site near it, and distances to $q$ are distances to this site. *Seeds* are: tests with the factor $1-\theta_q$, and flagged coarse sites. Then

```math
1=\sum_D\ \prod_{q\in D}(1-\theta_q)\prod_{q\notin D}\theta_q\ , \tag{6.3}
```

and we add $\mathrm{Bad}(U)$ to $D$ in every term. Radii in coarse units: links within distance $20b$ of $D$ are *frozen*, the other non-tree links are *active*; $X_q=\text{ball}(q,100b)$ is the support of a seed. Fix $D$ and consider the integrand on the support of its product (6.3).

*(a) What is rough is frozen.* Every test $q\notin D$ has $\theta_q\ne0$, so it passes with the thresholds $2\delta t$, $2\mathsf Wt$. By Lemma 4.1 (with $C_1$ increased so that $|\bar a_e|\le\frac14C_1t$) $V_e=e^{a_e}\bar V_e$ with $|a_e|\le C_1t$ for all links further than $\rho_0$ from $D$, in particular for active ones. A random branch of the block map at a site requires a plaquette with $r_p\ge c$ within distance $\rho_0$; this plaquette is in $D$; so all links read by the branch, and by $p(\tau|V)$, are frozen. The same holds for $V_*\neq V$, as $R_0+2\le b$, and for
$\mathrm{Bad}(V)$: it equals $\mathrm{Bad}_D(V)$, the set of corners of bad plaquettes in $D$. On links further than $2b$ from $D$ one has $V_*=V=W$. We *define* $V_*^D$ to be $V_*$ on links within $2b$ of $D$ and $W$ on the others. On the support considered $V_*^D=V_*$. In general it is capped: near the distance $2b$ all links are frozen and the tests are kept (item (c)), so the two definitions agree there. In the same way let $V^D$ be $V$ within $2b$ of $D$ and $W$ on the other links; on the support $V^D=V$, and $S_{V^D}-S_W$ has only rows near $D$, at most $C_L(1+b)^4$ per seed, with bounded entries.

*(b) The chart.* On active links $dV_e=j(a_e)\,da_e$, $a_e=\bar a_e+gZ_e$. We extend the integration to $a_e\in\mathbb R^3$ and insert the factor $\chi_e=\theta(|a_e|/C_1t)$ for every active link. It is $1$ on the support and excludes the other preimages of the exponential map.

*(c) Protectors.* For a factor $e^{w_\gamma}$ that reads active links let $\pi_\gamma$ be the product of $\theta(|a_e|/C_1t)$ over the active links $e$ it reads and of $\theta(4(r_p/t)-1)$ over the plaquettes $p\notin D$ which contain an active link and have a corner in $X_\gamma$. (So $\pi_\gamma=1$ if all $r_p\le\frac t2$, and $\pi_\gamma\ne0$ implies $r_p\le\frac34t$.) On the support $\pi_\gamma=1$. Hence, *as an identity for all $Z\in\mathbb R^n$*,

```math
\prod_{q\notin D}\theta_q\prod_e\chi_e\prod_\gamma e^{w_\gamma}=\prod_{q\notin D,\ d(q,D)\le60b}\theta_q\ \prod_{q\notin D,\ d(q,D)>60b}\{1+(\theta_q-1)\}\prod_e\{1+(\chi_e-1)\}\prod_\gamma\{1+\pi_\gamma(e^{w_\gamma}-1)\}. \tag{6.4}
```

Every bracket on the right is a bounded function on the whole space. This is what makes the expansion and its infinite version (Lemma 1.7) simple: no Hölder inequality and no tilted determinant is needed.

### 6.3 The exponent

The Gaussian measure. Let $\nu_D$ be the normalized, for complex $\beta$ complex, Gaussian measure on the active $Z$ with covariance $y\mathsf C/\beta$, $\mathsf C=\mathsf C^D(U)$ from (4.1) with the active set of $D$. With $\mathsf F\bar a+\mathsf j=-\mathsf e\mathsf j$ and (4.2),

```math
\tfrac12\lVert\mathsf La+\mathsf f\rVert^2=\tfrac12\lVert\mathsf L\bar a+\mathsf f\rVert^2-g\langle\mathsf e\mathsf j,Z\rangle+\tfrac{g^2}2\langle Z,\mathsf FZ\rangle,\qquad \mathsf F=\mathsf C^{-1}-\sum_{n\ge1}(-\mathsf e)^n\mathsf F .
```

So, with $n$ active links and $s_\beta=(2\pi/\beta)^{3/2}j(0)$, $\hat\jmath=j/j(0)$,

```math
e^{-\frac\beta2\lVert\mathsf La+\mathsf f\rVert^2}\prod_e j(a_e)da_e=s_\beta^{\,n}(\det\mathsf C)^{1/2}\,e^{-\frac\beta2\lVert\mathsf L\bar a+\mathsf f\rVert^2}\ e^{\beta g\langle\mathsf e\mathsf j,Z\rangle+\frac1{2}\beta g^2\langle Z,\sum_{n\ge1}(-\mathsf e)^n\mathsf FZ\rangle}\prod_e\hat\jmath(a_e)\ d\nu_D(Z). \tag{6.5}
```

(The powers of $g$ and $y$ cancel: $g^{3n}(2\pi y/\beta)^{3n/2}=(2\pi/\beta)^{3n/2}$.)

*The extracted scalar.* Let $\mathsf F^\flat$ be the form $\mathsf F$ at $U=1$ with all links active. Its determinant does not depend on the slice: two slices differ by the change of variables $a\mapsto a+d_0u(a)$ with $u=0$ at the roots, which has Jacobian one ($da\,du$ is Lebesgue measure on all links in either slice, and $u$ is determined by the tree links with a triangular matrix with entries $\pm1$), and the form is invariant under it, since $d_1d_0=0$ and $Q_rd_0u=0$. Put

```math
u'=u_{s+1}-4n_s^4\log z_\beta+(3L^4+1)n_s^4\log s_\beta-\tfrac12\log\det\mathsf F^\flat+\log\varLambda_0(1,1), \tag{6.6}
```

$\varLambda_0(1,1)$ at the flat pair and $z=0$. There are $4L^4n_s^4-(L^4-1)n_s^4=(3L^4+1)n_s^4$ non-tree links. The logarithms are the branches that are real for real $\beta$. What remains of these constants is a factor $s_\beta^{-1}$ for each frozen link and $\exp\frac12(\log\det\mathsf C+\log\det\mathsf F^\flat)$, which we expand by (4.2), the same formula being used for $\mathsf F^\flat$ in the slice $\sigma$.

*The classical value.* Write $\kappa^D_r=\frac12|(\mathsf L\bar a+\mathsf f)_r|^2$. If $U$ is unflagged within $30b$ of a row $r$, let $\kappa_r^\emptyset(U)$ be the same expression with all links active; $\kappa_r^D=\kappa_r^\emptyset$ if $d(r,D)>40b$. Terms of diameter larger than $b$ are all counted among the $T_X$. The terms of $\mathcal T$ of diameter at most $b$ which read no active link are functions of the frozen links near $D$, since terms that read only tree links vanish. Decompose $D$ into *clusters* $D_1,D_2,\dots$, two seeds being joined if
$X_q\cap X_{q'}\ne\emptyset$. Now we can state the two remaining hypotheses.

**(C)** For all $U$, with all slices,

```math
\sum_r\kappa_r^\emptyset(U)1[\text{ball}(r,30b)\cap\mathrm{Bad}(U)=\emptyset]-S_{\rm cl,s}(U)=\sum_Xc_X(U)\,1[X\cap\mathrm{Bad}(U)=\emptyset]+\sum_i\varrho_i(U).
```

The $c_X$ are gauge invariant, read the links and slices in $X$ only, and $y\sup_x\sum_{X\ni x}e^{(A+3)n(X)}|c_X|\le p\,g$ on unflagged fields, with derivatives up to order $R$. $\varrho_i$ belongs to the $i$-th cluster of $\mathrm{Bad}(U)$ (flagged sites being joined if their balls of radius $100b$ meet) and reads $U$ and the slices only within distance $50b$ of this cluster.

**(E)** For a cluster $D_i$ with $m_i$ seeds let

```math
\mathcal E_i=\sum_{r:\ d(r,D_i)\le40b}\big(\kappa_r^D-\kappa_r^\emptyset1[\text{ball}(r,30b)\text{ unflagged}]\big)+\{\text{terms of }\mathcal T\text{ without active link near }D_i\}+\sum_{i'}\varrho_{i'}(U),
```

the last sum over the clusters of $\mathrm{Bad}(U)$ contained in $D_i$; the local form of this sum is (11) of `rough.md`. Let $\Pi(V;D_i)$, $\Pi'(U;D_i)$ be the prices of the bad plaquettes of $V$ (threshold $t$) and $U$ (threshold $t'$) near $D_i$. On all real fields

```math
\mathcal E^\Pi_i:=\mathcal E_i+\Pi(V;D_i)-\Pi'(U;D_i)\ \ge\ c_jt^2m_i-C_L(1+b+S)^C(t^3+t\,e^{-c_Lb})\,m_i .
```

If $U$ has no flagged site within $100b$ of $D_i$, then $\mathcal E_i$, which depends on $U$, the frozen links and the tags only, has $R$ derivatives in $U$ at fixed frozen links and tags, in directions of size $t$, bounded by $C_L[(1+b)m_i]^C$.

By (3.1), (6.5), (C) and the definition of $\mathcal E_i$, on the support of (6.3),

```math
\mathcal T(U,V)= S_{\rm cl,s}(U)+\sum_i\mathcal E_i+\sum_Xc_X1[\cdot]+\sum_XT_X-g\langle\mathsf e\mathsf j,Z\rangle+\tfrac{g^2}2\langle Z,\mathsf FZ\rangle . \tag{6.7}
```

*Discussion of (E).* It is an energy bound for a difference. For seeds without coarse flag the subtracted term is the classical minimum, and (E) says that a fine field with a failed test has an excess energy above the minimizer. A bound $\mathcal T\ge c_Lt^2m$ without the subtraction would not suffice, because $\sum\kappa_r^\emptyset$ near $D_i$ can be of the order $C_L(1+b)^4t^2$. Near bad fine plaquettes the action is masked, and the energy comes from the price that the input terms $K$ carry. The output has to carry the price $\Pi'(U)$. (E) says that the price of the rough fine field, together with the action, pays for the price of the coarse field and for the seeds.

### 6.4 The list of labels

All supports are enlarged by $40b$ after projection to the coarse lattice; so they contain everything read by the windows of $\mathsf C$, $\bar a$ near their links. $\mathfrak L$ consists of:

1. seeds $q$, $X_q=\mathrm{ball}(q,100b)$;
2. tests $\theta_q-1$ and chart factors $\chi_e-1$;
3. *small scalar factors* $\pi_\gamma(e^{w_\gamma}-1)$, where $w_\gamma$ is: $-\beta T_X$; the cut-off tails $-\beta\mathfrak c_X$ of (11a) in `rough.md`, which are defined and bounded on all fields and carry no indicator; a chain of the linear or quadratic term in (6.5); $\log\hat\jmath(a_e)$; a term of the determinants (4.2), minus the corresponding term of $\mathsf F^\flat$; $-S_{{\rm loop},X}(V)$; $+S_{{\rm loop},s,X}(U)$; $(u_{g,s}+u_{f,s})S_{{\rm cl},s,X}(U)$; $-\beta c_X(U)$; a slot-free term $E_X(V)$; a path term of $I_s(U_*)-I_{s+1}(W)+\log\varLambda_z-\log\varLambda_0(1,1)$, with its flat value at $z=0$ subtracted; each with its indicator, in which $\mathrm{Bad}(V)$ is replaced by $\mathrm{Bad}_D(V)$;
4. *slot factors*: $\pi_XE_{X,I}(V)\psi_I$, $|I|>0$ (exactly $e^{E_{X,I}\psi_I}-1$, since $\psi_I^2=0$), and path terms of $D_z$ (again $e^{x\psi^+\psi^-}-1=x\psi^+\psi^-$);
5. exceptional factors $\kappa=(X,\mathcal F,I)$: $\pi_XK_{X,\mathcal F,I}(V)1[X\cap\mathrm{Bad}_D(V)=\mathcal F]\psi_I$;
6. paths of the operators $\mathsf Q^{(i)}$ of (5.6), which change the reference field from $W$ to $V_*^D$, and pairs $(k,i)$ of (5.7) with a path of $S_{V^D}-S_W$;
7. lines.

For a finite set $\mathsf A\subset\mathfrak L$ let $D$ be its set of seeds. $\mathsf A$ is *admissible* if all tests of item 2 are at distance more than $60b$ from $D$; the chart factors and all other labels refer to active links of $D$ where they are defined by active links; the supports of the exceptional factors are disjoint; the paths and pairs of item 6 meet the changed sets determined by $D$; two different slot factors of item 4 or 5 have no common fine letter (otherwise the product is zero, as $\psi_i^2=0$); and the words and lines form a valid set (§5). The weight $w(\mathsf A)=w(\mathsf A;U,U_*)$
is zero unless $\mathsf A$ is admissible and $X_{\mathsf A}\cap\mathrm{Bad}(U)=D\cap\mathrm{Bad}(U)$, all flagged seeds being flagged. Otherwise

```math
w(\mathsf A)=\int dV_{\rm fr}\,d(\mathrm{tags})\ \prod_{q\in D}(1-\theta_q)\prod_ie^{-\beta\mathcal E_i}\prod_{e\,\rm frozen}s_\beta^{-1}\ 1\Big[\bigcup_\kappa\mathcal F_\kappa=\mathrm{Bad}_D(V)\Big]\int d\nu_D(Z)\prod_{\substack{q\notin D\\d(q,D)\le60b}}\theta_q\ \Phi_{\mathsf A}(V,Z), \tag{6.8}
```

where $\Phi_{\mathsf A}\in\mathbb A$ is the product of the factors of items 2–5 and of the value of the valid set of lines on the ordered word (letters $X_i$ of the pairs)·(slot factors)·(product of the $\mathsf Q^{(i)}_{\Pi}$, reduced), with the coarse letters $X_k^\dagger$ of the pairs on the left of the result. (For flagged sites in $D$ the factor $1-\theta_q$ is absent.) If $D=\emptyset$ the outer integral is only over the tags read by $\mathsf A$.

### Lemma 6.1 (multiplicativity)

If $X_{\mathsf A}\cap X_{\mathsf B}=\emptyset$, then $w(\mathsf A\cup\mathsf B)=w(\mathsf A)w(\mathsf B)$, for every complex $\beta$ in (0.1).

*Proof.* Let $D_A,D_B$ be the seeds. Their distance is more than $200b$. So the frozen sets, the clusters $D_i$, the kept tests, the changed sets and the sets $\mathrm{Bad}_D(V)$ of $D_A\cup D_B$ are disjoint unions of those of $D_A$ and $D_B$, and the quantities attached to one of them do not read the other.

A factor of $\mathsf A$ reads links, tags, and entries of $\bar a,\mathsf C,\mathsf e,\mathsf F$ in its support before the enlargement by $40b$; these entries depend on $U$ and on the active set within distance $10b$, that is on $D$ within $30b$. A seed of $D_B$ within $30b$ would have a support that meets $X_{\mathsf A}$. So the factor is the same for $D_A$ and for $D_A\cup D_B$.

Admissibility and the indicator in (6.8) are the conjunction of the conditions for $\mathsf A$ and for $\mathsf B$: a flagged fine site in the support of a $\kappa\in\mathsf A$ is a corner of a plaquette of $D$, whose support meets $X_\kappa$, so it belongs to $D_A$. The same argument gives the condition on $\mathrm{Bad}(U)$. For words and lines see §5. The order of the operators $\mathsf Q^{(i)}$ matters only within one component: operators of different components are even and have no common coordinate, and the
hybrid field seen by a path of $\mathsf A$ depends only on classes which it reads.

*The integrals.* The integral over frozen links is a product. Given the frozen links, the slices and priorities are independent, $p(\tau|V)$ is a product over sites and links of factors that read only nearby links, and $\mathsf P(\cdot|V)$ is a product over the classes of Lemma 2.1(iii), each lying in the support of one component. The product $\Phi_{\mathsf A}\Phi_{\mathsf B}$ depends on the active variables $Z_{I_A},Z_{I_B}$ with $I_A,I_B$ in the supports. The marginal of $\nu_D$ on $I_A\cup I_B$ is the normalized
Gaussian with covariance $\frac y\beta\mathsf C[I_A\cup I_B]$. (Both sides are holomorphic in $\mathrm{Re}\beta>0$ and equal for real $\beta$.) $\mathsf C_{ee'}=0$ between $I_A$ and $I_B$, since their distance is larger than $b$. So the density is the product of the two marginals, also for complex $\beta$. The block $\mathsf C[I_A]$ is the same for $D_A$ and for $D_A\cup D_B$. ∎

### Theorem 6.2 (exact first sum, finite lists)

Assume (P), (L), (F), (A), (C), (G) and $y\ge y_0$, $|z|\le c_L$. Replace each of the lists of items 3 and 4 by a finite part, in the integrand (6.4). Then for every $U$ and every $U_*\in\mathcal R(U)$ the truncated integral equals

```math
e^{\,u'-\mathcal S'(U)}\ \mathrm{ev}_{U_*}\Big[\ \sum_{\substack{\{\Gamma_1,\dots,\Gamma_k\}\\\bigcup\mathcal F(\Gamma_i)=\mathrm{Bad}(U)}}\ \prod_iw(\Gamma_i)\Big]\,v_s(U_*),\qquad \mathcal S'=(\beta+u_{g,s}+u_{f,s})S_{\rm cl,s}+S_{\rm loop,s}, \tag{6.9}
```

the sum over the families of connected sets of labels with pairwise disjoint supports, $\mathcal F(\Gamma)=\Gamma\cap\mathrm{Bad}(U)$. Every $w(\Gamma)$ is an even element of $\mathbb A$ in which the numbers of $\psi^+$ and $\psi^-$ differ by a multiple of four. If $\mathcal F(\Gamma)=\emptyset$, $w(\Gamma)$ contains the factor $1[X_\Gamma\cap\mathrm{Bad}(U)=\emptyset]$; otherwise the factor $1[X_\Gamma\cap\mathrm{Bad}(U)=\mathcal F(\Gamma)]$. $w(\Gamma)$ reads $U,U_*$ and the auxiliary choices only in $X_\Gamma$.

*Proof.* Insert (6.3) in the integral. For fixed $D$ replace the reference field: by (5.6), $v_{s+1}(V_*)=\mathsf Q^{(k)}\cdots\mathsf Q^{(1)}v_{s+1}(W)$ on the support. Write $\mathcal C_{S_V}$ by (5.7). Apply Lemma 5.1, with the column $S_W$, to the ordered word $X_{i_1}\cdots X_{i_n}\,\mathrm{ev}_{V_*}[e^E\mathcal P(K)]\,\mathsf Q^{(k)}\cdots\mathsf Q^{(1)}$ for each set of pairs, and then treat the coarse letters as described after Lemma 5.3. The product $\mathcal P(K)$ is, by definition, the sum over sets of exceptional labels with disjoint supports whose flags exhaust $\mathrm{Bad}(V)=\mathrm{Bad}_D(V)$. Introduce the charts, (6.5), (6.6), (6.7). The scalar $e^{u'-\mathcal S'(U)}$ is
common to all $D$: the comparison action $\beta S_{\rm cl,s}(U)$ comes from (6.7), the other terms of $\mathcal S'$ have been added and are compensated by the labels in item 3. Apply (6.4) and multiply out the brackets. These are finitely many factors. The sums over the lines and over the paths of $\mathsf Q$ converge absolutely by (5.3), (5.5). The result is $\sum_{\mathsf A}w(\mathsf A)$ over all $\mathsf A$ with $D\cap\mathrm{Bad}(U)=\mathrm{Bad}(U)$. By Lemma 6.1 and Lemma 1.1 this is the sum over families of connected sets, and
the condition becomes $\bigcup\mathcal F(\Gamma_i)=\mathrm{Bad}(U)$. The indicator is contained in the definition of $w$; it is automatically satisfied for the components of a set $\mathsf A$ that contains all flagged seeds, because a flagged site in $X_\Gamma$ is a seed whose support meets $X_\Gamma$.

Parity and charge: the words of $E$ and $K$ have these properties by assumption, the words of $\mathsf Q^{(i)}_\Pi$ by Lemma 5.2(ii), those of $D_z$ have one $\psi^+$ and one $\psi^-$, the pairs of (5.7) conserve the particle number, and the lines preserve the charge. Locality was shown in the proof of Lemma 6.1. ∎

### Theorem 6.3 (`ext:ch5-gas`)

Assume in addition (E), $\lVert E\rVert+\lVert K\rVert\le g$ in the norms of level $s+1$ with an exponent $A_{\rm in}\ge1$, $L\ge C(A+4)$, and $|z|\le g$. Then (6.9) holds for the complete, infinite lists, with $\mathcal A'(U)$ on the left side. The sum over the families converges absolutely. The activities of the truncated integrals converge to those of the full one, termwise and in the norms of §7. They are holomorphic in $\beta$, $z$, and in the arrays $E,K$.

*Proof.* On a finite torus the measure (6.8) for given $D$ has finite total variation: the frozen links and tags have a finite measure and $\nu_D$ has a density with finite modulus, $\le(|\beta|/\mathrm{Re}\beta)^{n/2}$ times a probability measure. The number of $D$ is finite. The factors of items 3 and 4 satisfy $\sum_\gamma\sup\lVert\pi_\gamma(e^{w_\gamma}-1)\rVert<\infty$ by the bounds of Theorem 7.4, step 1. So Lemma 1.7 applies for each $D$, and the truncated integrals converge to the full one. By Theorem 7.4 the sums
over connected sets satisfy the hypothesis of Lemma 1.3 with a majorant that is common to all truncations. So the right side converges, with the same limit. A uniformly convergent sum of holomorphic functions is holomorphic. ∎

### Theorem 6.4 (the density of level $s$)

Under the hypotheses of Theorem 6.3, for $y\ge y_0$,

```math
\mathcal A'(U)=e^{u'-\mathcal S'(U)}\ \mathrm{ev}_{U_*}\big[e^{E'(U,U_*)}\ \mathcal P(K')(U,U_*)\big]\,v_s(U_*)\qquad\text{for all }U\text{ and all }U_*\in\mathcal R(U), \tag{6.10}
```

with $E'$, $K'$ given by (1.3)–(1.5) for the activities $w(\Gamma)$. Terms of $E'$ carry the indicator that their support is unflagged, terms $K'_{X,\mathcal F}$ the indicator $X\cap\mathrm{Bad}(U)=\mathcal F$. They are even, have charge divisible by four, commute, and after the average over the tags they are covariant under coarse gauge transformations, translations and signed permutations of the axes. They are holomorphic in $(\beta,z,E,K)$.

*Proof.* Lemma 1.5 with $\mathcal B=\mathrm{Bad}(U)$. Its hypothesis is Theorem 7.4. Symmetry: all laws of the tags are invariant, all constructions (chart, windows, tests, $W$, repair) are covariant, and the assignment of supports uses only distances. Therefore the arrays are covariant, if anchors are assigned covariantly: a term which comes from a single term of $E$ gets the parent of its anchor, the others are divided equally among the sites of their support. ∎

---

## 7. Bounds on the activities

In this section $\Gamma$ is a connected set of labels, $n(\Gamma)=n(X_\Gamma)$.

### Lemma 7.1 (complex coupling)

The modulus of the marginal of $\nu_D$ on a set $I$ of $d_I$ real coordinates is at most $\exp\{9d_I(1+\log y)^{-60}\}$ times the density of the real Gaussian law $\mathbb P$ with covariance $y\mathsf C[I]/\mathrm{Re}\beta$. If $I$ consists of the coordinates in $X_\Gamma$, the factor is at most $e^{n(\Gamma)/8}$ for $y\ge y_0$.

*Proof.* The density is $(\beta/2\pi y)^{d_I/2}(\det\mathsf C[I])^{-1/2}\exp\{-\frac\beta{2y}Z^T\mathsf C[I]^{-1}Z\}$. Its modulus is the real density times $(|\beta|/\mathrm{Re}\beta)^{d_I/2}=\exp\{\frac{d_I}4\log(1+(\mathrm{Im}\beta/\mathrm{Re}\beta)^2)\}$, and $|\mathrm{Im}\beta|/\mathrm{Re}\beta\le6(1+\log y)^{-30}$. Further $d_I\le C_L(1+b)^4n(\Gamma)$ and $b\le C(1+\log y)^2$. ∎

It is essential to take the marginal first. The modulus of the full density would cost a factor exponential in the volume.

### Lemma 7.2 (tails)

Let $\mathsf q$ be a set of labels $\theta_q-1$ and $\chi_e-1$ in $\Gamma$. Then, with $\lVert Z\rVert$ the maximum over the coordinates in $X_\Gamma$,

```math
\mathbb E\Big[(1+\lVert Z\rVert)^k\prod_{\ell\in\mathsf q}1[\ell\ne0]\Big]\le C_{L,k}(1+b)^{C}n(\Gamma)^{C}\ (C_Le^{-c'S^2})^{|\mathsf q|}.
```

*Proof.* If $\chi_e\neq1$, then $|a_e|\ge C_1t$, $|\bar a_e|\le\frac14C_1t$, so $|Z_e|\ge\frac34C_1S$. If $\theta_q\ne1$ with $d(q,D)>60b$, then all links within $30b$ of $q$ are active and $U$ is unflagged there. By Proposition 4.4, $|Z_e|>c_LS$ for some $e$ within $\rho_0$ of $q$. Choose such a link for each label; there are at most $C_L$ choices per label, and each link is chosen by at most $C_L$ labels. So at least $|\mathsf q|/C_L$ distinct links have $|Z_e|\ge c_LS$. The covariance is bounded by $4K_0$, so
$\mathbb E\exp\{c\sum_{e\in q_0}|Z_e|^2\}\le C^{|q_0|}$ for small $c=c(K_0)$, and Chebyshev's inequality bounds the probability for a given set $q_0$ by $C^{|q_0|}e^{-cc_L^2S^2|q_0|}$. Combine this with the moments of $\lVert Z\rVert\le\sum_e|Z_e|$ by the Cauchy–Schwarz inequality. ∎

### Lemma 7.3 (derivatives)

Let $\Gamma$ contain no flagged coarse site, $o\in X_\Gamma$. For $k\le R$ and directions $|\xi_e|\le t'(1+d(o,e))^P$ the derivatives $\partial^kw(\Gamma)$ are bounded by the right side of the estimate for $w(\Gamma)$ in Theorem 7.4, step 2, times $p\,n(\Gamma)^C$, and in addition times $y^{C}$ if $\Gamma$ contains a seed.

*Proof.* On $X_\Gamma$ one has $|\xi_e|\le\lambda t$, $\lambda=2(1+(2b+1)n(\Gamma))^P$. So up to the factor $\lambda^R\leq p\,n(\Gamma)^C$ we may take $|\xi_e|\le t$. The norm $\lVert F\rVert_{(R)}=\sum_{k\le R}\frac1{k!}\sup|\partial^kF|$ is submultiplicative. All factors are smooth in $U$ except the following: the values $K_{X,\mathcal F}$, the indicators in $V$, the law of $\tau$ and of $V_*$. By 6.2(a) the last two and $\mathrm{Bad}_D(V)$ depend on frozen links, which are integration variables that do not move with $U$. The functions $K_{X,\mathcal F}$ may read active links.
Let $I_K$ be the set of active links read by the exceptional labels of $\Gamma$. For $e\in I_K$ use $V_e$ instead of $Z_e$ as integration variable: $Z_e=g^{-1}(\log(V_e\bar V_e(U)^{-1})-\bar a_e(U))$, on the support of the protector. Hold $V_e$, $e\in I_K$, and $Z_e$, $e\notin I_K$, fixed. The boundary of the chart does not contribute, since $\pi_\kappa$ is smooth and vanishes there. The derivative now acts on:

* the Gaussian density in the variables $Z_I$, as a function of $\mathsf C[I]$ and of $Z_{I_K}(U)$. $\mathsf C[I]^{-1}\le2K_0$, the derivatives of $\mathsf C[I]$ are at most $p\,t\,n(\Gamma)^C$ by Proposition 4.2, and $\partial^kZ_e$ is at most $g^{-1}p\,t\,n(\Gamma)^C\le p\,n(\Gamma)^C$. So the logarithmic derivative $-\frac12\mathrm{tr}\,\mathsf C^{-1}\partial\mathsf C-\frac\beta{2y}\partial(Z^T\mathsf C^{-1}Z)$ and its derivatives are polynomials in $Z$ of degree at most $2$ with coefficients $p\,n(\Gamma)^C$;
* the Jacobian of $V_e\mapsto Z_e$, similarly;
* the smooth factors: $\partial^kV_e$ is at most $p\,t(1+|Z|)^C$. Derivatives of $\theta_q$, $\pi_\gamma$, $\chi_e$ in directions of size $t$ are at most $p$, since their arguments are divided by $t$; those of the kernels are bounded by (G), those of the regular coefficients $E_{X,I}$ by the norm (directions of size $pt$ cost $p^R$);
* $e^{-\beta\mathcal E_i}$ and the seeds: a derivative costs at most $|\beta|[C_L(1+b)n(\Gamma)]^C$ by (E). This gives the powers of $y$.

At most $R$ derivatives occur in all. The Leibniz rule with the submultiplicative norm gives the claim; the polynomial in $Z$ is controlled by Lemma 7.2. ∎

### Theorem 7.4 (activities; `prop:ch5-activities`, first part of `prop:ch5-large`)

Let the hypotheses of Theorem 6.3 hold, $y\ge y_0$. Give $w(\Gamma)$ the norm $\lVert w(\Gamma)\rVert$: the supremum over $U$, $U_*$, with weights $h^{|I|}(1+d_o(I))^P$, and with derivatives up to order $R$ if $\Gamma$ contains no coarse flagged site. Then

```math
\sup_x\sum_{\substack{\Gamma:\,x\in X_\Gamma\\\text{no seed, no label of item 2}}}e^{(A+1)n(\Gamma)}\lVert w(\Gamma)\rVert\le p\,(g+\lVert E\rVert+|z|),\qquad
\sup_x\sum_{\substack{\Gamma:\,x\in X_\Gamma\\\text{all others}}}e^{(A+1)n(\Gamma)}\lVert w(\Gamma)\rVert\le C'e^{-c'S^2}. \tag{7.1}
```

*Proof. Step 1: bounds of the single labels.* We bound the supremum of the factor over all $Z$, all frozen links and tags, with $\lVert\cdot\rVert_{(R)}$, summed over the labels whose support contains a given site, with weight $e^{(A+3)n}$. Consider first labels that do not read a link within $20b$ of $D$.

| label | bound | reason |
|---|---|---|
| $-\beta T_X$ | $p\,g$ | (3.2): $3y\,p\,(t^3+te^{-c_Lb})\le p\,g$ |
| linear, quadratic term of (6.5) | $p\,e^{-c_Lb}\leq p\,g$ | Prop. 4.2(iii); $\lvert Z_e\rvert\le p$ on the protector |
| $\log\hat\jmath(a_e)$ | $p\,g^2$ | $\hat\jmath(a)=1+O(\lvert a\rvert^2)$ |
| determinants | $p\,g$ | difference from $U=1$: Prop. 4.2(ii) along $U_\theta$ of Lemma 4.3; chains: $e^{-c_Lb}$ |
| $S_{\rm loop}$, $(u_g+u_f)S_{\rm cl,s}$ | $p\,g^2$ | (3.2), $\lvert u_g+u_f\rvert\le C_L$ |
| $-\beta c_X$ | $p\,g$ | (C) |
| $E_X$, $E_{X,I}\psi_I$ | $p\,\lVert E\rVert$ | norm of $E$, (7.2), (5.3) |
| $K_{X,\mathcal F,I}\psi_I\,e^{\mathrm{Re}\beta\Pi(V;\mathcal F)}$ | $p\,\lVert K\rVert$ | value norm with price, Lemma 7.3 |
| gluino scalar and $D_z$ paths | $p\,(g+\lvert z\rvert)$ | see below |

*Covers.* Let $X$ be a set of fine sites with $n_{b_{s+1}}(X)=n$. The projection of the balls gives a connected chain of $n$ balls of radius $b_{s+1}/L+1$. Walk along a spanning tree of their intersection graph, at most $2n$ steps, and cut the walk into pieces of $L$ steps. Each piece has diameter at most $C(b+L)$. So the projection, enlarged by $40b$, has

```math
n(X_\gamma)\le C\,(1+n/L). \tag{7.2}
```

A path of coarse length $|\pi|$ adds at most $C(1+|\pi|/b)$. The factor $e^{(A+3)Cn/L}\le e^{n/4}$ is paid by a quarter of the weight $e^n$ of the input norm, for $L\ge4C(A+3)$. The constant $e^{C(A+3)}$ of each slot or line is paid by (5.3), first for $L$ large and then for $h$ large. The rest is contained in $p$. Passing from the anchored norm to the hit norm over coarse sites costs $C_L(1+b)^4$ and another quarter of the weight, as in `lem:ch5-anchorhit`: $\sum_oe^{-d(o,o')/4(2b+1)}\le C(1+b)^4$.

*Slots.* A slot factor is decorated as after (5.3): each letter carries the choice open, sender or acceptor, with its line. The support of the decorated label contains its lines. If the given site lies on the line of a letter and not in $X$, sum first over the position of the letter at the cost of a part of $e^{c'|\pi|}$. This multiplies the bound by $C$ times the number of letters, at most $C\,2^{d}$, which is paid by $h$. The moment satisfies $(1+d_{o'}(I'))^P\le2^P(1+d_o(I))^P\prod(1+l_i)^P$.

*Gluino paths.* The expansion is chosen such that each term vanishes at the flat field for $z=0$ ([kernels.md](../matter/kernels.md), Lemma 4.1). First let $|\pi|\le Lb$ (length in fine units). Such a path does not wind around the torus, since $n_s\ge b^2$. The surfaces between $\pi$ and the coordinate paths from one of its points lie within coarse distance $4b$ of $\pi$, inside the support. So in the axial gauge at a point of $\pi$ the protector gives $|\log|\le p\,t$ for all links read. By (G) and Cauchy's inequality in $z$ (Lemma 6.1 there) the terms are at most $p(g+|z|)e^{-c'|\pi|}$, summed over $\pi$ through a site. Now let $|\pi|>Lb$. This includes all paths that wind. No smallness of the links is needed: the terms cost at most $C_Le^{-c'|\pi|}\le C_Le^{-c'Lb/2}e^{-c'|\pi|/2}\le g\,e^{-c'|\pi|/2}$ by (0.2).

*Labels near $D$.* Determinant terms that read frozen links or see the boundary of the active set number at most $C_L(1+b)^4$ per seed and are bounded by $C_L$, apart from chains, which are small. Gluino terms that read a link near $D$, the paths of $\mathsf Q^{(i)}$ and the pairs of (5.7) are not small, but by (G) their sum over all paths meeting $X_q$ is at most $H=C'(1+b)^{C'}$, with $e^{c'|\pi|}$. They are attachments in the sense of Lemma 1.6. All other labels obey the table also near $D$, because the quoted bounds hold for every active set and every value of the frozen links.

*Step 2: integration.* Fix the labels of $\Gamma$, with $m$ seeds. We bound $w(\Gamma)$ times the price factor $e^{\mathrm{Re}\beta_s\Pi'(U;\Gamma)}$ of the output, $\Pi'=0$ if $\Gamma$ has no coarse flag. The indicator $\bigcup\mathcal F_\kappa=\mathrm{Bad}_D(V)$ in (6.8) shows that the exceptional labels supply $e^{-\mathrm{Re}\beta\Pi(V)}$. As $\lvert\beta_s-\beta\rvert\le C_L$ and $\Pi'(U;\Gamma)\le C_Lt'm$, the exponent is $-\mathrm{Re}\beta\sum_i\mathcal E_i^\Pi$ up to $C_Lt'm$. By (6.8), (E) and Lemma 7.1,

```math
\lVert w(\Gamma)\rVert\le p\,n(\Gamma)^Cy^{C1[m>0]}e^{n(\Gamma)/8}\ e^{-\mathrm{Re}\beta(c_jt^2-p(t^3+te^{-c_Lb}))m+C_Lt'm}\ \big(Cy^{3/2}\big)^{C_L(1+b)^4m}\ \prod_{\ell}\varepsilon(\ell), \tag{7.3}
```

where $\varepsilon(\ell)$ is the bound of step 1 for the labels of items 3–6 with their lines, and $\varepsilon(\ell)=C_Le^{-c'S^2}$ for item 2 by Lemma 7.2. Here $|s_\beta^{-1}|\le Cy^{3/2}$, there are at most $C_L(1+b)^4$ frozen links per seed, and derivatives are treated by Lemma 7.3. The prefactor $p\,n^C$ occurs once per component, not once per label.

Since $\mathrm{Re}\beta\,t^2\ge\frac12S^2$ and $\mathrm{Re}\beta\,p\,t^3\le p\,g$, a seed has the weight

```math
\exp\{-\tfrac12c_jS^2+C'(1+b)^{C'}(1+\log y)\}\le e^{-c'S^2} \tag{7.4}
```

by (0.2), even after multiplication by the factor $(1+H)e^H$ of the attachments, by $y^{C}$, and by $(1+b)^4e^{(A+4)n(X_q)}$ from the sum over the position. Decorated seeds satisfy the hypothesis of Lemma 1.6.

*Step 3: summation.* Apply Lemma 1.3(i) with the exponent $A+2$ to the decorated labels. The conditions of admissibility and of matching lines are dropped. $B\le p(g+\lVert E\rVert+\lVert K\rVert+|z|)+C'e^{-c'S^2}$ is small. The factor $p\,n^Ce^{n/8}$ is absorbed in the spare exponent and in $p$. Without seed there is no exceptional label, since $\mathrm{Bad}_D(V)=\emptyset$. This gives the first bound of (7.1). For the second multiply the weights of seeds and of the labels of item 2 by $e^{c'S^2/2}$. The hypothesis of Lemma 1.3 still holds; every
$\Gamma$ in question contains at least one such label; divide by $e^{c'S^2/2}$. ∎

### Corollary 7.5 (after the second expansion; rest of `prop:ch5-large`)

Under the same hypotheses the arrays of Theorem 6.4 satisfy, in the hit norm with exponent $A$, $R$ derivatives for $E'$ and values for $K'$,

```math
\lVert E'\rVert\le p\,(g+\lVert E\rVert+|z|),\qquad \lVert K'\rVert\le C'e^{-c'S^2},
```

and the part of $E'$ made of terms with a seed or a label of item 2 is at most $C'e^{-c'S^2}$. If the regular activities are changed by terms $\rho$ with hit norm at most $c(1+b)^{-4}$, each of which is nonzero only on fields with a flagged site in its support, these terms can be included in $K'$ with the same bound.

*Proof.* $E'$: Lemma 1.3(ii), $4\mathsf vB\le\frac12$ since $(1+b)^4p\,g\to0$; terms with a seed as in step 3. $K'$: in (1.5) the labels are the exceptional polymers $\Gamma_a$, with weights $C'e^{-c'S^2}$ in the hit norm, and $X_c$ with weight $2\lVert E'_{X_c}\rVert$. Multiply the first by $e^{c'S^2/2}$, apply Lemma 1.3(i), divide once. For the last statement note that a term with a flagged site in its support meets the $K'$ which carries this flag; expand $\prod(1+\rho)$ and join the terms to the $K'$ by Lemma 1.1. ∎

### Corollary 7.6 (orders; the size of the scalar)

(i) Let every label of items 3 and 4 have an integer $k_\ell\ge1$ with $\varepsilon(\ell)\le p\,g^{k_\ell}$ in step 1. The sum of all terms of $E'$ with $\sum k_\ell\ge k$ is at most $p\,g^k$, for each fixed $k$. Here a label may first be divided into several, $f=f'+f''$, for instance by a Taylor expansion of $T_X$.

(ii) The sum of all terms of $E'$ which contain a factor $E$ and one more small label, a second $E$, a seed or a tail, is at most $p\,(\lVert E\rVert^2+(g+|z|)\lVert E\rVert)$.

(iii) What remains of the dependence on $E$ is, up to $C'e^{-c'S^2}\lVert E\rVert$, the sum over single terms $f=E_{X,I}\psi_I$ of $\mathcal Tf(U)=\int d\nu(Z)\chi(Z)f(V(U,Z))$, lines included, with $\chi$ even in $Z$ and supported in $|Z_e|\le c_LS$ on the links read by $f$.

(iv) $|u'-u_{s+1}|\le C'(1+\log y)\,n_s^4$.

*Proof.* (i), (ii) Let $\epsilon_*=c\,p_1^{-1}$ with a scale polynomial $p_1$ larger than those in step 1, times $(1+b)^{4}$. Replace $\varepsilon(\ell)$ by $\varepsilon(\ell)(\epsilon_*/g)^{k_\ell}$, for $E$ by $\varepsilon(\ell)\epsilon_*/\lVert E\rVert$, for $z$ by $\varepsilon(\ell)\epsilon_*/|z|$, and multiply seeds and tails by $e^{c'S^2/2}\geq g^{-k}$. The hypothesis of Lemma 1.3 still holds, so the majorant is at most $1$. Every term in question has at least the stated number of multipliers; dividing by them gives $(g/\epsilon_*)^k=p\,g^k$, respectively $p\lVert E\rVert(\lVert E\rVert+g+|z|)$.

(iii) A single label $f$ gives $\int d\nu\,\pi_Xf$. Let $\chi=\prod\theta(2|Z_e|/c_LS)$ over the links within $\rho_0$ of those read by $f$. If $\chi\ne0$, then $\pi_X=1$ by Proposition 4.4 and the choice of $C_1$. So the difference is an integral over $\{\chi\neq1\}$, bounded by Lemma 7.2.

(iv) (6.6): $|\log z_\beta|,|\log s_\beta|\le C(1+\log y)$; $|\log\det\mathsf F^\flat|\le C_Ln_s^4$ by (F), $|\log\varLambda_0(1,1)|\le C_Ln_s^4$ by (G). ∎

---

## 8. Scalars with small support

Let $f=f_X$ be a slot-free term of $E$ with anchor $o$, $n_{b_{s+1}}(X)<L^{1/3}$. Then $\mathrm{diam}X\le(2b_{s+1}+1)L^{1/3}$ in fine units, so $X$ lies within coarse distance $2b$ of the parent $o'$ of $o$, for large $y$. We are in the region of Lemma 4.3. For fine fields $\mathsf u$ on $X$ use $\lVert\mathsf u\rVert=\sup_e|\mathsf u_e|(1+d(o,e))^{-P}$, $P\ge2$, $d$ in fine units.

### Proposition 8.1 (response of the fine field; `ext:ch5-response`)

Write $U=e^{t'\mathsf y}$ in the axial gauge at $o'$, $\lVert\mathsf y\rVert'=\sup_{b'}|\mathsf y_{b'}|(1+d(o',b'))^{-P}\le C$, and let $|Z_e|\le c_LS$. There is a gauge transformation of the fine field, depending on $U$ only, after which $V_e=e^{t\mathsf u_e}$ on $X$ with

```math
\mathsf u=T\mathsf y+\mathsf e+\tfrac gt\,\mathsf Z,\qquad T\mathsf y=\tfrac{t'}t\mathsf A_0\mathsf y,\qquad \lVert\mathsf e\rVert\le p\,g ,
```

$\mathsf Z$ linear in $Z$ up to an error at most $p\,t(1+|Z|)^C$. The same holds for the derivatives of order $\le R$ in $\mathsf y$; those of order at least two belong to the error. Moreover

```math
T\mathsf y=\mathsf c+\mathsf l+\mathsf r,\qquad \lVert\mathsf c\rVert\le\frac{C_j}L\lVert\mathsf y\rVert',\quad\lVert\mathsf l\rVert\le\frac{C_j}{L^2}\lVert\mathsf y\rVert',\quad\lVert\mathsf r\rVert\le\frac{C_j}{L^3}\lVert\mathsf y\rVert' , \tag{8.1}
```

$\mathsf c$ constant and $\mathsf l$ linear in $x-o$.

*Proof.* By (4.3) the logarithm of the fine field at $Z=0$ is $t'(\mathsf A_0\mathsf y+d_0u)$ up to $p\,t^2$, where $|u|\le p$ on $X$. The gauge transformation $e^{-t'u}$ (with the sign for which it removes $d_0u$) changes the logarithms to $t'\mathsf A_0\mathsf y+O(p\,t^2)$, since commutators are of second order. Divide by $t$. The error is $p\,t\leq p\,g$. The fluctuation $e^{\bar a+gZ}e^{-\bar a}$ adds $g$ times a linear function of $Z$, up to $p\,g\,t(1+|Z|)^C$. Derivatives: Propositions 4.2(ii), 4.5.

Let $\mathsf v=\mathsf A_0\mathsf y$. By (L), with $1+d(o',b')\le(1+d(o',e))(1+d(e,b'))$ and the exponential weight of the rows, $|\nabla^i\mathsf v(x)|\le C_jL^{-1-i}(1+\rho/L)^P\lVert\mathsf y\rVert'$ for $i\le2$, $\rho=|x-o|$. Let $\mathsf c=\mathsf v(o)$, $\mathsf l_\mu(x)=\sum_\nu(\nabla_\nu\mathsf v_\mu)(o)(x-o)_\nu$ and $\mathsf r=\mathsf v-\mathsf c-\mathsf l$. The first two bounds are clear. For $\rho\le L$ telescoping along a lattice path gives $|\mathsf r(x)|\le C\rho^2\sup|\nabla^2\mathsf v|\le C_jL^{-3}(1+\rho)^2$. For $\rho>L$ bound the three
parts separately:

```math
|\mathsf r|\le C_j\big\{L^{-1}(2\rho/L)^P+L^{-1}+\rho L^{-2}\big\}\le C_jL^{-3}(1+\rho)^P,
```

because $P\ge2$, $L^{-1}\le L^{-3}\rho^2$ and $\rho L^{-2}\le L^{-3}\rho^2$. The factor $t'/t\le2$ changes constants. ∎

### Lemma 8.2 (zeros of a short scalar; `lem:ch5-zeros`)

Let $f$ be a $C^5$ gauge invariant function of the links in a box of $\mathbb Z^4$, defined near the identity, with $f(1)=0$ and with Hessian at the identity zero on pairs of affine potentials. Put $\hat f(\mathsf u)=f(e^{t\mathsf u})$. For constant $\mathsf c,\mathsf c_i$, affine $\mathsf l,\mathsf l'$ and arbitrary $\mathsf v$

```math
\hat f(0)=0,\ \ D\hat f(0)=0,\ \ D^2\hat f(0)[\mathsf c,\mathsf v]=0,\ \ D^2\hat f(0)[\mathsf l,\mathsf l']=0,\ \ D^3\hat f(0)[\mathsf c_1,\mathsf c_2,\mathsf c_3]=0,\ \ D^3\hat f(0)[\mathsf c_1,\mathsf c_2,\mathsf l]=0,\ \ D^4\hat f(0)[\mathsf c_1,\dots,\mathsf c_4]=0 .
```

*Proof.* The first and fourth are the hypothesis. $D\hat f(0)$ is a linear functional on copies of $\mathfrak{su}(2)$, invariant under simultaneous rotations (constant gauge transformations); its average over rotations is zero, so it vanishes. Differentiate $f(V^\lambda)=f(V)$ in $\lambda$ at $\lambda=0$: $Df(V)[\delta_\lambda V]=0$, where $\delta_\lambda V=\pm d_0\lambda$ at $V=1$. Differentiate in $V$ at $V=1$ in the direction $\mathsf v$. As $Df(1)=0$, we get $D^2\hat f(0)[d_0\lambda,\mathsf v]=0$. A constant field is $d_0\lambda$ with $\lambda$ linear.

Now let $V_\mu(x)=\exp\{t(\sigma\mathsf c_\mu+\sigma^2\mathsf l_\mu(x))\}$ with a small real $\sigma$, and $\lambda(x)=\exp\{\sigma t\sum_\nu\mathsf c_\nu(x-o)_\nu\}$. With $A=\sigma t\sum_\nu\mathsf c_\nu(x-o)_\nu$ the transformed link is $\lambda(x)V_\mu(x)\lambda(x+\hat\mu)^{-1}=e^{A}\,e^{\sigma t\mathsf c_\mu+\sigma^2t\mathsf l_\mu}\,e^{-A-\sigma t\mathsf c_\mu}$. By the Campbell–Hausdorff formula its logarithm is, up to $O(\sigma^3)$,

```math
\sigma^2t\,\mathsf l_\mu+\tfrac12\big([A,\sigma t\mathsf c_\mu]-[A,\sigma t\mathsf c_\mu]-[\sigma t\mathsf c_\mu,A]\big)=\sigma^2\Big\{t\,\mathsf l_\mu(x)+\tfrac{t^2}2\sum_\nu(x-o)_\nu[\mathsf c_\nu,\mathsf c_\mu]\Big\}=:\sigma^2t\,\mathsf l''_\mu(x),
```

and $\mathsf l''$ is affine. By invariance and the first four identities $\hat f(\sigma\mathsf c+\sigma^2\mathsf l)=\hat f(\sigma^2\mathsf l''+O(\sigma^3))=\frac{\sigma^4}2D^2\hat f(0)[\mathsf l'',\mathsf l'']+O(\sigma^5)=O(\sigma^5)$. In the Taylor expansion of the left side the coefficient of $\sigma^3$ is $\frac16D^3\hat f(0)[\mathsf c^3]+D^2\hat f(0)[\mathsf c,\mathsf l]$, and the second term is zero. The coefficient of $\sigma^4$ is
$\frac1{24}D^4\hat f(0)[\mathsf c^4]+\frac12D^3\hat f(0)[\mathsf c,\mathsf c,\mathsf l]+\frac12D^2\hat f(0)[\mathsf l,\mathsf l]$, and the last term is zero. With $\mathsf l=0$ the quartic form vanishes, and then the middle term. Polarize. ∎

### Proposition 8.3 (`prop:ch5-scalar`)

Let $f$ satisfy the hypotheses of Lemma 8.2 (`def:ch5-zeros`(i)). For $\mathcal T$ of Corollary 7.6(iii)

```math
|\mathcal Tf|_{o'}\le\Big(C_jL^{-5}+C'(1+b)^{C'}S^{-2}+p\,g\Big)|f|_o .
```

*Proof.* On $X$ the logarithms $t\mathsf u$ are at most $p\,t$. So derivatives in $\mathsf u$ and left derivatives differ by factors $1+O(p\,t)$ and lower derivatives with a factor $p\,t$, and $|D^k\hat f(\theta\mathsf u)[\mathsf v_1,\dots,\mathsf v_k]|\le C_j|f|_o\prod\lVert\mathsf v_i\rVert$, $0\le\theta\le1$, $k\le R$. The fields $e^{\theta t\mathsf u}$ have no flagged site in $X$, because their plaquettes have logarithms $\theta\log V_p+O(p\,t^2)$ and $r_p(V)\le\delta t$ by Proposition 4.4.

Consider the $i$-th derivative in $\mathsf y$ with directions $\lVert\mathsf y_k\rVert'\le1$. Terms in which a derivative acts on the Gaussian law, or a second or higher variation of the fine field occurs, contain a factor $p\,g$ (Propositions 4.2, 8.1). The rest is $\int d\nu\,\chi\,D^i\hat f(\mathsf u)[T\mathsf y_1,\dots,T\mathsf y_i]$. For $i\ge5$ it is at most $C_jL^{-5}|f|_o$. Let $i\le4$. Replace $\mathsf u$ by $T\mathsf y+\frac gt\mathsf Z$, at a cost $p\,g$, and expand in $\frac gt\mathsf Z$ to first order. The term of first order is odd
in $Z$, the law and $\chi$ are even, so it integrates to zero. The remainder uses at most $i+2\le6\le R$ derivatives and is at most $C_j(g/t)^2\,\mathbb E\lVert\mathsf Z\rVert^2|f|_o\le C'(1+b)^{C'}S^{-2}|f|_o$. The integral of $\chi$ is $1+O(e^{-c'S^2})$. There remains $D^i\hat f(T\mathsf y)[T\mathsf y_1,\dots,T\mathsf y_i]$. Expand it at $0$ to total order four. The remainder has five arguments $T\mathsf y$ or $T\mathsf y_k$ and is at most $C_jL^{-5}|f|_o$. Insert (8.1) in all arguments of the terms of order
$k\le4$. By Lemma 8.2 the surviving combinations are: order two: $(\mathsf l,\mathsf r)$, $(\mathsf r,\mathsf r)$, at most $L^{-2-3}$; order three: $(\mathsf c,\mathsf c,\mathsf r)$, $(\mathsf c,\mathsf l,\mathsf l)$ or smaller, $L^{-1-1-3}$, $L^{-1-2-2}$; order four: $(\mathsf c,\mathsf c,\mathsf c,\mathsf l)$ or smaller, $L^{-1-1-1-2}$. ∎

### Corollary 8.4 (zeros of a sum)

Let $f_1,\dots,f_n$ be gauge invariant terms without slots with the same anchor $o$ and short supports, and suppose that only the sum $f=\sum_kf_k$ satisfies the hypotheses of Lemma 8.2. Then there are functions $\mathsf Z_k$ of the coarse links with $\sum_k\mathsf Z_k=0$, gauge invariant and supported where $\mathcal Tf_k$ is, such that $|\mathcal Tf_k-\mathsf Z_k|_{o'}$ is bounded as in Proposition 8.3 with $|f_k|_o$ on the right.

*Proof.* For each $k$ do the expansion in the proof of Proposition 8.3. The splitting (8.1) depends on $o$, $o'$ and $\mathsf y$ only and not on $k$. Let $\mathsf Z_k(\mathsf y)$ be the sum of those terms of the Taylor polynomial of $\hat f_k(T\mathsf y)$ that contain one of the seven expressions of Lemma 8.2. These expressions are linear in $f_k$, and they vanish for $f$. So $\sum_k\mathsf Z_k=0$. In the axial gauge at $o'$ a gauge transformation is a constant rotation of $\mathsf y$, and $\hat f_k$ is invariant under it. The other terms are bounded as before. ∎

This is the form that is used: the fit of the coupling removes the constant and the affine Hessian from the sum of the short terms at an anchor and not from each term.

The old text has $C'(1+b)^{C'}(t+S^{-2})$; here $t$ is replaced by $p\,g$, which contains a power of $S$. In the use (`thm:ch5-inherited`) the error $\varepsilon$ contains $p\,g$ anyway.

---

## 9. The first density

The bare density is $\prod_pe^{\frac{\beta_{\rm bare}}2\mathrm{Tr}U_p}w(U_p)\,\Psi_{\Pi(U)}$, $w=f*f$ smooth and central with support in $r_p<\frac1{120}$, $w(1)>0$, $\Pi(U)=\frac12(1+\mathrm{sign}H(U))$; it is zero where some $w(U_p)=0$. By `lem:ch5-collar`, $0\le w\le w(1)$ and $\log\frac{w(U_p)}{w(1)}=-\kappa r_p^2+\varrho(r_p^2)$ for small $r_p$, $\kappa\ge0$, $\varrho(0)=\varrho'(0)=0$. (The proof given there is complete and elementary.)
The reference data at level $N$ are $H_N=\Pi$, $C_N=0$, $I_N=0$, so $v_N(U)=\Psi_{\Pi(U)}$ for capped fields. We take the repair cap at level $N$ smaller than $\frac1{120}$.

### Theorem 9.1 (`ext:ch5-startup`, `prop:ch5-startup`)

Let $\beta_N=\beta_{\rm bare}+2\kappa$ satisfy (0.1) with $y=x_N$, $t=t_N=y^{-1/2}S_N$. Define $S_{\rm cl,N}(U)=\sum_p\frac12r_p^2\,1[X_p\cap\mathrm{Bad}(U)=\emptyset]$, $X_p$ the corners of $p$, and $S_{\rm loop,N}=0$. For every $U$ and $U_*\in\mathcal R(U)$

```math
\prod_pe^{\frac{\beta_{\rm bare}}2\mathrm{Tr}U_p}w(U_p)\,\Psi_{\Pi(U)}=e^{u_N-\beta_NS_{\rm cl,N}(U)}\ \mathrm{ev}_{U_*}\big[e^{E_N(U)}\mathcal P(K_N)(U,U_*)\big]\,v_N(U_*),\qquad u_N=6n_N^4\big(\beta_{\rm bare}+\log w(1)\big). \tag{9.1}
```

$E_N$ consists of the terms $\varrho(r_p^2)$ with support $X_p$ and the indicator that $X_p$ is unflagged. It has no slots, $\lVert E_N\rVert\le C't^4$, and each term vanishes at $U=1$ together with its Hessian on *all* directions. Further $\lVert K_N\rVert\le C'e^{-c'S_N^2}$. Both norms are at most $w_N/1000$ for $y\ge y_0$. The arrays are holomorphic in $\beta_N$ and have the symmetries of §6.

*Proof.* $\mathrm{Tr}U_p=2-r_p^2$. If $X_p$ is unflagged, then $r_p\le t$ and the factor of $p$ is $e^{\beta_{\rm bare}}w(1)\,e^{-\frac12\beta_Nr_p^2+\varrho(r_p^2)}$. If $X_p$ contains a flagged site, write the factor as

```math
e^{\beta_{\rm bare}}w(1)\ \mathsf k_p,\qquad \mathsf k_p=e^{-\frac12\beta_Nr_p^2}\ \frac{w(U_p)}{w(1)}\,e^{\kappa r_p^2},\qquad 0\le\frac{w(U_p)}{w(1)}e^{\kappa r_p^2}\le e^{4\kappa}.
```

No logarithm of $w$ and no division by it occurs, so the zeros of $w$ are harmless. This gives (9.1) for the scalars, with $\prod\mathsf k_p$ over the plaquettes touching $\mathrm{Bad}(U)$.

*Regular terms.* $r_p^2$ is a smooth function of the links which vanishes to second order at $U_p=1$. Its first derivative in a direction of size $t$ is at most $Cr_pt\le Ct^2$, its derivatives of order $i\ge2$ at most $C_it^i$. A derivative of $\varrho(r_p^2)$ contains either $\varrho'(r_p^2)=O(t^2)$ and one such factor, or at least two such factors. So $|\varrho(r_p^2)|$ and all derivatives up to order $R$ are at most $C_Rt^4$. The support has cover number $1$. $\varrho(r_p^2)=O(r_p^4)$ gives the zeros.

*Gluino state.* On the support of the bare density $U$ is capped, all $r_p<\frac1{120}$, and so is $U_*$. They differ only on $\mathcal N(U)$, within $R_0+1$ of flagged sites. By (5.6), $\Psi_{\Pi(U)}=\mathsf Q^{(k)}\cdots\mathsf Q^{(1)}\Psi_{\Pi(U_*)}$, all intermediate fields are capped, their ranks are congruent to $\mathrm{rank}P_+$ mod $4$ (Theorem `thm:index`), and Lemma 5.2 applies. The kernel of $\Pi$ on capped fields is a sum of exponentially decaying path terms (locality of the overlap operator). To have bounded terms on all fields, also where
$w$ vanishes, we use the bounded extension of these terms in [change of the reference state](../../n1/research/overlap_adjoint_20261205/overlap_occupied_rotation_dec24.md) §2; it agrees with the original on the support, and off the support both sides of (9.1) are zero. Turn the ordered words into words in $\mathrm{ev}_{U_*}$ by Lemma 5.1 with the column $S=1$ on one lattice, $P=P'=\Pi(U_*)$, $B=1$. Then $A=1$, $\varLambda=1$, $\mathsf G'=0$, $\mathsf M=P$, $\mathsf E_h=P$, $\mathsf E_p^\dagger=1-P$. The lines are paths of the kernel of $\Pi(U_*)$. (5.3) holds with
constants depending on $h$ only.

*Components.* Labels are: flagged sites with support of radius $r_1=2(R_0+2)$; the paths of the $\mathsf Q^{(i)}$; lines. A set of labels has the weight $\prod\mathsf k_p\times$(its words and lines), $\prod$ over the plaquettes touching its flagged sites, averaged over the priorities. (1.1) holds as in Lemma 6.1; there is no integration over links. A plaquette or a class of changed links belongs to one component, because the supports of its flagged sites meet. By Lemma 1.1 the density is a sum over families of components whose flags exhaust $\mathrm{Bad}(U)$, times
$e^{\sum\varrho(r_p^2)}$ over unflagged $X_p$. Each component contains a flag, so this is already of the form (9.1), and $K_{N;X,\mathcal F}$ is the sum of the components with union of supports $X$ and flags $\mathcal F$.

*Size.* Let a component have $m'$ flags. Each is a corner of a bad plaquette, which has four corners; so there are at least $m'/4$ bad plaquettes. The norm contains the price (3.3), and $c_{\rm d}\le1$. So for each bad plaquette $|e^{-\frac12\beta_Nr_p^2}|\,e^{\frac14\mathrm{Re}\beta_Ntr_p}\le e^{-\frac14\mathrm{Re}\beta_Nt^2}\le e^{-S_N^2/8}$. All other $\mathsf k_p$ are at most $e^{4\kappa}$. A site lies on $24$ plaquettes. So $\prod|\mathsf k_p|\le\exp\{(-\frac{S_N^2}{32}+96\kappa)m'\}$. By (5.5) and (5.3) the paths and lines are attachments with $H\le C'$, and the changed links number at most $C'm'$. Lemmas 1.6 and 1.3 give the hit norm $C'e^{-c'S_N^2}$ as in
Theorem 7.4, step 3.

*Comparison with $w_N=x_{N+1}^{-1/2}t_N$.* $t^4/w_N\le2t^3y^{1/2}=2y^{-1}S_N^3\to0$ and $y^{1/2}t^{-1}e^{-c'S_N^2}\to0$. ∎

**Relation to the quoted input.** In the normalization of `ch05.tex` ("at the bare level the classical part is $\sum_p\frac12r_p^2$") the difference between $\beta_N\sum\frac12r_p^2$ and the comparison action on good fields is zero. The terms $y\,t^5$ and $y\,t^3e^{-cb}$ of `prop:ch5-startup` are absent, and no linear term $b_ft\,r_p$ is needed. Three remarks for other normal forms of the first action. (a) With $\mathsf A_p=\frac12(U_p-U_p^\dagger)$ one has the identity $\frac12r_p^2=\frac12|\mathsf A_p|^2+\frac18r_p^4$, so writing the action by the anti-Hermitian part changes it in the
fourth order. (b) Let $\tilde S$ be another local action whose terms, combined in the same supports, agree with those of $S_{\rm cl,N}$ up to the fourth order in the logarithms. Then $E_N$ gets the additional terms $\beta_N(\tilde S_X-S_{{\rm cl},X})$, of size $p\,y\,t^5$, with zero value and Hessian; $p\,yt^5/w_N\le p\,y^{-1/2}\to0$. (c) If the kernels of $\tilde S$ are cut at distance $b$, the cut costs $p\,y\,t^3e^{-c'b}$ for terms of degree at least three. If quadratic terms are cut, the zeros of the Hessian on affine fields must be checked separately.

The coupling enters (9.1) only through $u_N$ and the factors $e^{-\frac12\beta_Nr_p^2}$. $\mathsf Q$, $\varrho$, $\kappa$ do not depend on it. So holomorphy in $\beta_N$ is clear.

---

## 10. Transport of insertions

There are two maps. The *pull-back* evaluates a coarse insertion on the fine lattice. The *forward transfer* $T_s$ integrates a fine insertion at fixed coarse field. Only the first has finite range.

### Theorem 10.1 (pull-back)

Let the step be `eq:ch3-step` with the column $S_V$, as in §6. For a polynomial $F(U,\chi)$ in the coarse gluino with coefficients bounded measurable in $U$ put

```math
(\mathsf T^*F)(V,\lambda)=\int dU\sum_\tau p(\tau|V)k_\tau(V,U)\int d\chi\,\mathsf K_{S_V}(\chi,\lambda)\,F(U,\chi),
```

$\mathsf K$ the normalized Gaussian of `prop:ch3-map`(v). Then: (i) $\mathsf T^*$ is linear, $\mathsf T^*1=1$, and the unnormalized integrals of $F$ against the density of level $s$ and of $\mathsf T^*F$ against that of level $s+1$ agree. (ii) If $F$ reads links and gluinos in a set $Y$ of coarse sites, $\mathsf T^*F$ reads fine links and gluinos within distance $(2j+8)L$ of $\{Ly:y\in Y\}$. (iii) If $F_1,F_2$ are even and the coarse distance of $Y_1,Y_2$ is larger than $4j+16$, then $\mathsf T^*(F_1F_2)=\mathsf T^*F_1\ \mathsf T^*F_2$.

*Proof.* (i) $\int dU\,k_\tau=1$, $\sum_\tau p=1$, $\int d\chi\,\mathsf K=1$ (`prop:ch3-kernel`, `prop:ch3-map`). All functions of the links are bounded and the gluino integrals are finite sums, so Fubini's theorem gives the identity; it is `thm:block`(ii) for the pair of consecutive levels, read as an identity of integrals of polynomials. (ii) $Q_b$, $b=(y,y+\hat\mu)$, reads the cubes $\mathsf D_y,\mathsf D_{y+\hat\mu}$ of side at most $(2j+6)L$ and straight lines of length $L$ between them. A row of $S_V$ with base $y$ reads $\lambda$ and $V$ within distance $jL$ of $Ly$. $\mathsf K$ is a Gaussian of mean $S_V\lambda$ and covariance
$(1-S_VS_V^T)C^{-1}$, a finite matrix whose entries $(y,y')$ vanish unless the rows overlap. So the integral of a monomial in $\chi$ is a polynomial in entries of these matrices with indices in $Y$. (iii) Given $V$, the choices $\tau$ at different sites and links are independent, and so are the $U_b$ given $V,\tau$. $F_1$ and $F_2$ read disjoint groups of these variables, since the cubes at coarse distance larger than $2j+8$ are disjoint. The Gaussian covariance between $\chi$ on $Y_1$ and on $Y_2$ vanishes. For even factors Wick's rule gives the product. ∎

By iteration the same holds for the map from level $t$ to level $N$, with the ranges added in the units of each level. This is the form in which exact factorization is used for reflection positivity in `ch09.tex` (`eq:ch9-factor`): one step uses at most $4j+16\le b$ coarse units. It is essential there that the column is built with $V$. With a column built from a repaired field, as in `rem:ch3-aux`, the choices on one connected rough region of any size are made together, and (iii) would fail on the fields where such a region reaches both
supports.

### Definition of the forward transfer

An *insertion* $G$ of level $s+1$ is a triple $(u_G,E_G,K_G)$ of a number, a regular and an exceptional array, with the parity condition below. It acts on densities (6.1) as the derivative

```math
G\cdot\mathcal A=\partial_\zeta\ e^{u_{s+1}+\zeta u_G-\mathcal S}\,\mathrm{ev}\big[e^{E+\zeta E_G}\mathcal P(K+\zeta K_G)\big]v\Big|_{\zeta=0} . \tag{10.1}
```

$\zeta$ is a nilpotent parameter, $\zeta^2=0$, commuting for even $G$ and anticommuting for odd $G$, so that $\zeta G$ is even. The parameters $\zeta_1,\dots,\zeta_q$ of several insertions are adjoined to the algebra $\mathbb A$. All results of §§1–7 hold with this larger algebra, since they use only that it is a commutative Banach algebra (even part). Let $u',E',K'$ be the output of Theorem 6.4 for the input perturbed by $\sum\zeta_aG_a$. For a nonempty $I\subset\{1,\dots,q\}$ let $\Gamma_s(I)$ be the coefficient of $\prod_{a\in I}\zeta_a$ in $(u',E',K')$, where a constant contained in $E'$ may be moved to $u'$. Put
$T_sG=\Gamma_s(\{G\})$.

### Theorem 10.2 (forward transfer; replaces `inp:ch8-transfer`)

Under the hypotheses of Theorem 6.3:

(i) *Exactness.* $T_s$ is linear, $T_s1=1$ for $1=(1,0,0)$, and $\int dV\langle\Omega_+,(\prod_aG_a)\cdot\mathcal A_{s+1}\rangle=\int dU\langle\Omega_+,T_s(\prod_aG_a)\cdot\mathcal A'\rangle$, where $T_s(\prod_aG_a)=\sum_{\{I_1,\dots,I_l\}}\Gamma_s(I_1)\cdots\Gamma_s(I_l)$ is the sum over the partitions of $\{1,\dots,q\}$ (products in the sense of (10.1) with several parameters). In particular normalized expectations are preserved.

(ii) *Composite insertions.* If the input is perturbed by $\sum_I\zeta_I\Gamma_{s+1}(I)$, $\zeta_I=\prod_{a\in I}\zeta_a$, then $\Gamma_s(I)=T_s\Gamma_{s+1}(I)+\mathcal N_s(I)$, where $\mathcal N_s(I)$ is the sum of the terms with at least two factors $\Gamma_{s+1}(I_1),\dots,\Gamma_{s+1}(I_l)$, $I$ the disjoint union of the $I_k$. For one insertion $\mathcal N_s=0$.

(iii) *Size and support.* With the norms of the arrays ($E'$ with $R$ derivatives, $K'$ in value), all with exponent $A$, and for insertions whose supports contain a fixed site, the total weight of $\Gamma_s(I)$, $|I|=q$, is at most $p^{q}\prod_a\lVert G_a\rVert$. The terms of $T_sG$ with support not contained in the $r$-neighbourhood of the projected support $X_G$ sum to at most $p\,e^{-A'r/(2b+1)}\lVert G\rVert$, for each $A'<A$ of the prescribed list.

(iv) *Separated insertions.* Let the projected supports of $G_1$, $G_2$ have distance $d$. Then

```math
T_s(G_1G_2)=T_sG_1\ T_sG_2+\Gamma_s(\{1,2\}),\qquad \lVert\Gamma_s(\{1,2\})\rVert\le p\,e^{-A'd/(2b+1)}\lVert G_1\rVert\lVert G_2\rVert .
```

*Proof.* (i) The input $\mathcal A_{s+1}$ with arrays $u_{s+1}+\sum\zeta_au_{G_a}$, etc., is mapped by one step to $e^{u'-\mathcal S'}\mathrm{ev}[e^{E'}\mathcal P(K')]v_s$ with the perturbed output, by Theorem 6.4. The functional $\int\langle\Omega_+,\cdot\rangle$ is preserved for every value of the parameters, `thm:block`(i). Compare the coefficients of $\zeta_1\cdots\zeta_q$. A factor $\exp(\sum_I\zeta_I\Gamma(I))$ and the corresponding expansion of $\mathcal P$ give the sum over partitions, because $\zeta_a^2=0$. Linearity: the coefficient of $\zeta$ is linear in $G$, as a second factor of $G$ has $\zeta^2=0$. For $G=1$
only $u_{s+1}$ is changed to $u_{s+1}+\zeta$, and $u'=u_{s+1}+\dots$ by (6.6). (ii) is the same expansion in the perturbation $\sum\zeta_I\Gamma_{s+1}(I)$.

(iii) In the expansions of §6 and Lemma 1.5 replace the weight $\varepsilon(\ell)$ of a label of $G_a$ by $\epsilon_*\varepsilon(\ell)/\lVert G_a\rVert$ with $\epsilon_*=p_1^{-1}$ as in Corollary 7.6. The hypothesis of Lemma 1.3 holds, and the majorant is at most one. The coefficient of $\prod_{a\in I}\zeta_a$ contains a label of each $G_a$. Undo the replacement. The derivatives and moments cost $p$, once. For the support: a term of $T_sG$ is made of a connected set of labels, one of which is a label of $G$. If its support contains a point at distance $r$ from $X_G$, then
$n(X)\ge r/(2b+1)$; use the spare exponent $A-A'$ of the weight.

(iv) In $\Gamma_s(\{1,2\})$ each term contains a label of $G_1$ and one of $G_2$ and has connected support, so $n(X)\ge d/(2b+1)$. ∎

**Bare words.** An observable of the bare lattice is a word $\hat O$ in the letters $Y_i=a_i+(\mathcal Ja^\dagger)_i$ in front of the vector, not a word in the letters $\mathrm{ev}(\psi)$. The $Y_i$ anticommute, since $\{Y_i,Y_k\}=\mathcal J_{ki}+\mathcal J_{ik}=0$. For such insertions use a third list of labels: even (or, with $\zeta$, evenly completed) words in $Y$, always on the left of all other operators. Lemma 5.1 covers ordered words of arbitrary letters. The lines from the letters of $\hat O$ use the kernels $\mathsf M,1-\mathsf M,\mathsf E_p,\mathsf E_h$ without the projections; they have the same bounds. If two bare words are joined, or a bare word
has been transported once, the result consists of words in $\mathrm{ev}(\psi)$. So the third list occurs only in the first step.

### 10.3 Why finite range fails for $T_s$

Take a real field $\phi_x$, $x\in\mathbb Z/n$, with action $\frac12\sum_x\{(\phi_x-\phi_{x+1})^2+m^2\phi_x^2\}$, $m>0$, and the block map $\Phi_y=\phi_{Ly}+$ independent Gaussian noise with density $\propto e^{-\frac\alpha2\zeta^2}$. The conditional law of $\phi$ given $\Phi$ is Gaussian with precision matrix $\mathsf B=-\Delta+m^2+\alpha\,1_{L\mathbb Z}$ and mean $\alpha\,\mathsf B^{-1}(\sum_y\Phi_y\delta_{Ly})$. $\mathsf B$ is an irreducible positive definite matrix with nonpositive off-diagonal entries, so all entries of $\mathsf B^{-1}=\int_0^\infty e^{-\tau\mathsf B}d\tau$ are strictly positive. Hence

```math
T(\phi_0)=\alpha\sum_y(\mathsf B^{-1})_{0,Ly}\,\Phi_y\quad\text{with all coefficients}>0,\qquad T(\phi_0\phi_x)-T(\phi_0)\,T(\phi_x)=(\mathsf B^{-1})_{0x}>0\ \text{for all }x .
```

The support of a one-site insertion becomes the whole lattice, and distant insertions do not factorize exactly. Both effects are exponentially small. In the gauge model the leading order has the same structure, with $\mathsf F^{-1}$ in place of $\mathsf B^{-1}$. So a statement with a fixed range and exact factorization cannot be derived from the properties of the block map, and we do not claim it.

**What the later text uses.** `ch08.tex` uses the identity `eq:ch8-exact`, linearity, $T_s1=1$, the possibility of following products as insertions of their own, and bounds for the joining terms. These are (i)–(iv). Wherever a sentence says "supports are enlarged by a fixed number of sites" it has to be read with the exponential weight of (iii), and "factorizes" with the error in (iv). For $d\ge b^2$ the error is $e^{-cb}$, smaller than any power of $g$. The contraction rates for insertions of given weight (`thm:ch8-linear`) are *not* proved here; the bounds in (iii) contain $p$.

---

## 11. Where the citations of the older text are treated

| place in `ch05.tex`, `ch08.tex` | quoted | what is used | here |
|---|---|---|---|
| `ext:ch5-energy` | Lemma 10.3, Cor. 10.4 | lower bound of the exponent near seeds | `rough.md`, Theorem 5 |
| `ext:ch5-cov` | Lemmas 10.5, 10.6, 10.8, Prop. 10.7 | windows, guards, variations of the fine field | Props. 4.2, 4.4, 4.5 |
| `ext:ch5-kernels` | comparison with §119.2 | nothing | – |
| `ext:ch5-gas` | Lemma 11.1, (11.9) | exact families with flags, infinite lists | Theorems 6.2–6.4 |
| `prop:ch5-tree` | Lemma 12.1, (12.14) (comparison) | tree bound of the logarithm | Lemmas 1.2–1.4 |
| `prop:ch5-activities`, `prop:ch5-large` | §§11–12 | hit bounds of the activities | Theorem 7.4, Cors. 7.5, 7.6 |
| `ext:ch5-lowgauge` | (14.3), (14.4), Lemma 14.1, (15.2)–(15.6) | first two orders of the gauge field | not here (companion file `loop.md`); its classical part is hypothesis (C) |
| `thm:ch5-inherited`, scalar case | Lemma 13.1 | five powers of $L^{-1}$ | Prop. 8.3 |
| `ext:ch5-response` | (13.6)–(13.11) | $T\mathsf y=\mathsf c+\mathsf l+\mathsf r$ | Prop. 8.1 |
| `lem:ch5-zeros` | (13.12) | Taylor zeros | Lemma 8.2 |
| `ext:ch5-startup` | Lemma 16.1, (16.2)–(16.5) | form of the first density | Theorem 9.1 |
| `inp:ch8-transfer` | Prop. 118.6, Lemma 118.7, §§126–128 | exact transport, supports, products | Theorems 10.1 (also for `eq:ch9-factor` of `ch09.tex`), 10.2 |

The low orders `prop:ch5-generated`, the contraction of terms with two open slots, and the readings are not among these citations and are not treated here.

## 12. Numerical tests

The following identities were tested on small random examples, with errors at the level of rounding: the first sum with component-dependent weights, the logarithm and the restoration formula (1.5) with flags on six sites, order by order; completing the square with the windowed covariance for complex $\beta$, and (4.2) for the determinants; the independence of $\det\mathsf F^\flat$ of the slice (two dimensions, $L=3$); $\mathcal C_S(\bigwedge B)\Psi_P=\varLambda\bigwedge(1+\mathsf G')\Psi_{P'}$ and the rule (5.2) for random ordered words of six letters ($\dim F=8$, $\dim G=4$); the rotation of Lemma 5.2 between
projections of ranks $4$ and $8$ with vanishing overlap, also after $\mathcal P_4$; the change of the column (5.7), summed to the end; the formula for $\mathsf l''$ in Lemma 8.2 and $\frac12r^2=\frac12|\mathsf A|^2+\frac18r^4$. Such tests support the algebra. They do not test the estimates.
