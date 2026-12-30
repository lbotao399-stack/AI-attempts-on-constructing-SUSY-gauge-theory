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
| `ext:ch5-gas` | Theorem 6.3, Theorem 6.4 | proved from the hypotheses (P), (L), (F), (A), (E), (C), (G) of §3 |
| `ext:ch5-cov` (i), (ii), (iii) | Propositions 4.2, 4.4, 4.5 | proved from (P), (L), (F), (A); (F) contains a slightly sharper bound of second derivatives than the old text |
| `lem:ch5-firstsum`, `prop:ch5-tree` ("Lemma 12.1, (12.14)") | Lemmas 1.1–1.6 | proved, no hypothesis |
| `prop:ch5-activities`, `prop:ch5-large` ("§§11–12") | Theorem 7.4, Corollaries 7.5, 7.6 | proved from the same list as Theorem 6.3 |
| `lem:ch5-zeros` ("(13.12)") | Lemma 8.2 | proved, no hypothesis |
| `ext:ch5-response`, `prop:ch5-scalar` ("Lemma 13.1") | Propositions 8.1, 8.3 | proved from (P), (L), (F), (A) |
| `ext:ch5-startup`, `prop:ch5-startup` | Theorem 9.1 | proved; the only external facts are kernel bounds of the gluino projection |
| `inp:ch8-transfer` | Theorems 10.1, 10.2 | proved in a corrected form, see 0.2, item 4 |
| repaired reference field | Lemma 2.1 | proved, no hypothesis; replaces the older construction |

### 0.2 Gaps and differences from the quoted statements

1. **Energy.** The old text says: "the classical action is at least $c_Lt^2m'$ on a region with $m'$ seeds". It does not say
   what has been subtracted. What enters the expansion is the *difference* between the fine action (with the noise term) and
   the coarse comparison action near the seeds. We state this as hypothesis (E) in §3 and use only this form. If the companion
   document `fluctuation.md` proves the bound for the unsubtracted action only, (E) is still open. The unsubtracted bound
   does **not** imply it.
2. **Local form of the action.** The old text never defines the classical action $S_{\rm cl,s}$ on rough fields. We list what is
   needed as hypotheses (A) and (C). At the first level (A) is verified here (Lemma 3.1). At lower levels (A) and (C) are
   statements about the classical recursion and the low orders. They are not proved in this document.
3. **Gluino kernels.** Summability of the gluino kernels in a capped background, and the cost of a change of the reference state,
   are used in the form (G) of §3. Complete proofs are in the project notes linked there. We re-prove the algebra (Lemmas 5.1, 5.2).
4. **Transport.** The sentence "the transfer enlarges supports by a fixed number of sites and factorizes on distant even
   insertions" is **false** for the forward transfer $T_s$ of `ch08.tex` (fine insertion, conditioned on the coarse field). A
   counterexample is in §10.3. It is true for the transpose, which evaluates coarse insertions on the fine lattice (Theorem 10.1).
   For $T_s$ the correct statement has exponentially decaying supports and an exponentially small joining term (Theorem 10.2).
   This is all that the later text uses.
5. **Repair.** The reference gluino state needs a gauge field with small plaquettes everywhere. We use a conditional Haar
   measure (Lemma 2.1). Its range is not bounded; it extends over a connected rough region. This is harmless in the
   expansion, because a rough region lies in one component.
6. **Start.** With the action of `ch05.tex` ("at the bare level the classical part is $\sum_p\frac12r_p^2$") the difference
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

These hold because $\log(1+b)=O(\log\log y)$, $\log S=(\log\log y)^2$, $b\ge c(\log y)^2$.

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
\sup_x\sum_{X\ni x}e^{(A+3)n(X)}\,|T_X|\le p\,(t^3+t\,e^{-c_Lb}),\qquad \sup_x\sum_{X\ni x}e^{(A+3)n(X)}|S_{{\rm loop},X}|\le p\,t^2 , \tag{3.2}
```

the second one on all fields without flagged site in $X$.

**(E)** *Energy near seeds*, and **(C)** *classical comparison*, are formulated in §6.3, when the quantities have been defined. (C) is the classical part of `ext:ch5-lowgauge` (companion files `linear-flow.md`, `loop.md`), (E) is `ext:ch5-energy` (companion file `fluctuation.md`) in the precise form in which it is used.

**(G)** *Gluino kernels.* There is a cap $\eta_L>0$ such that for gauge fields $W$ (fine) and $U_*$ (coarse) with all plaquettes and all $\lVert U_{*,b}-W(\text{straight path of }b)\rVert$ at most $\eta_L$, and wave factor $|z|\le c_L$:

1. The matrix $A$ of `prop:ch3-det`, built with $P=H_{s+1}(W)$, $P'=H_s(U_*)$, the column $e^{z/2}S_W$ and the graph $C_{s+1}(W)$, is invertible, and $\varLambda_z>0$ for real $z$. The functions $\log\varLambda_z$, $I_{s+1}(W)$, $I_s(U_*)$ are sums of gauge invariant local terms. The matrices $\mathsf M$, $\mathsf G'$, $C_s$, $C_{s+1}$, $H_s$, $H_{s+1}$ and the open ends $\mathsf E_h,\mathsf E_p$ are sums of terms attached
to connected read sets ("paths" $\pi$) of length $|\pi|$, covariant under gauge transformations and lattice symmetries, holomorphic in $z$. With weight $e^{c'|\pi|}$ the row and column sums are finite, bounded by constants $C_L$ independent of the volume, also after $R+2$ derivatives in the links. The open ends satisfy, with $P$ moments of the coarse distance, $\sup_i\sum_Y\le C_jL^{-3/2}$ and
$\sup_Y\sum_i\le C_jL^{5/2}$. At $W=1,U_*=1,z=0$ one has $\mathsf G'=C_s=0$ and $I_{s+1}=I_s=0$.
2. Let $W',W''$ be capped fields that differ only on links in a set $S$. Then there is an operator $\mathsf Q$ on the fine Fock space with $\mathsf Qv_{s+1}(W')=v_{s+1}(W'')$ which is a sum of ordered words in creation and annihilation operators; each word is attached to a finite set of paths which all meet $S$; the words of each such set change the particle number by a multiple of four; and the sum of the absolute values of the coefficients with weight $h$ per letter and
$e^{c'|\pi|}$ per path, after the reduction to words with distinct slots, is at most $\exp(C_{L,h}|S|)$.

*Where (G) is proved.* Item 1: [curved transfer](../../n1/research/overlap_adjoint_20261205/overlap_occupied_curvature_dec24.md) §§1–4 with the powers for the schedule in [kernels](../../n1/research/overlap_adjoint_20261205/overlap_order_kernels_dec26.md) §3; `prop:ch4-transfer`. Item 2: [change of the reference state](../../n1/research/overlap_adjoint_20261205/overlap_occupied_rotation_dec24.md) §§1, 3, 4 and
[simultaneous changes](../../n1/research/overlap_adjoint_20261205/overlap_occupied_regions_dec24.md) §2. We recall the algebra of item 2 in Lemma 5.2. These proofs do not depend on the estimates of the present document.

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
