# One scalar moment for the exact-zero-mass comparison

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
task `overlap-adjoint-20261205`, adjoint overlap D01.2.
Li Botao, human operator. Claude Opus 5.6 (Anthropic), author, 29 December 2026 UTC.

Inputs, all in [the vanishing-mass packet](../mass_gap_d01_vanishing_sea_mass_20261229/README.md)
with its hypotheses and notation:

* [Start (1)–(2)](../mass_gap_d01_vanishing_sea_mass_20261229/start.md)
  **3cc9e9851f44921a7fe34230080840151579639c**;
* [Source (1)–(3)](../mass_gap_d01_vanishing_sea_mass_20261229/source.md)
  **74fb77bf805a2f4a52abec18c636b0a808baaa30**;
* [Columns (1)](../mass_gap_d01_vanishing_sea_mass_20261229/columns.md)
  **4a8f3e944abb6d423a55c7f035d67727fd19f89a**;
* [Paths (1), §2](../mass_gap_d01_vanishing_sea_mass_20261229/paths.md)
  **ea7fb6bb5871b683f5a3a603c3a2602d8e0e20d4**.

Here $a=a_N$, $u=\lceil N^\theta\rceil$, $\rho=L^{-\lceil\sqrt u\rceil}$ and
$m=az$ with $\rho/2\le z\le\rho$. $P_N$ is a polynomial in $1+N$ that may change
between uses. The brackets $[\,\cdot\,]_m$ and $[\,\cdot\,]_0$ integrate against
the gauge and history weight $d\mu$ **before** the Pfaffian and divide by
$\mathcal Z_m$ and $\mathcal Z_0$. $\mathbb E_m$ is the probability law with
density $p_m/\mathcal Z_m$.

## 1. A pointwise bound at zero mass

Fix one draw, and $0<m\le1/2$. By Source (2)–(3) the skew form $K_mC^{-1}$ on
the whole space $E_c$ is $\kappa$ times a unitary skew form, with
$\kappa=\sqrt{1-c^2}/d_c$ and $d_c^2=c^2+m^2(1-c^2)$. So there is a unitary
frame of canonical pairs $\pi_j$, each at one height $c_j$, and the undivided
unscaled coefficient at mass $m$ is
$$
 \Omega_m=\prod_j\big(d_j+s_j\pi_j\big),\qquad s_j=\sqrt{1-c_j^2},\qquad
 p_m=\prod_j d_j .                                                  \tag{1}
$$
This matches the exponents of Source (2). On the kernel $d_j=m$ and $s_j=1$. At
$m=0$ the same product is $\prod_j(c_j+s_j\pi_j)$. It is polynomial, so it holds
on every kernel stratum without an inverse.

Write $W_0(l_1,\dots,l_k)$ for the coefficient of $\Omega_0$ on ordered rows.
Let $L=\{j:c_j\le m\}$, including the kernel, and $H=\{j:c_j>m\}$. Put
$$
 p_{0,H}=\prod_{j\in H}c_j,\qquad p_{m,L}=\prod_{j\in L}d_j,\qquad
 R_m=\prod_{j\in H}\frac{c_j}{d_j}\le1,\qquad
 p_{0,H}\,p_{m,L}=R_m\,p_m .
$$

**Lemma.** For every even $k$ there is a constant $C_k$, independent of the
number of pairs, with
$$
 \boxed{\ \sum_{c_1,\dots,c_k\ge0}\big|W_0(fE_{c_1},l_2E_{c_2},\dots,l_kE_{c_k})\big|
 \le C_k\,\sqrt m\,\|fK_m\|\ \prod_{i=2}^k\frac{\|l_i\|}{\sqrt m}\ R_m\,p_m .\ }  \tag{2}
$$
Each slot runs independently over all distinct heights, and heights may agree.
The sum is zero for odd $k$. One may take
$C_k=\sqrt{8/3}\,\sum_{h=0}^{k/2}\binom{k}{2h}(k-2h-1)!!\,\sqrt{(2h)!}\,(7/3)^{(h+1)/2}$,
with $(-1)!!=1$.

**Proof.** The heights decide which slots $A$ lie in $L$. As
$\Omega_0=\Omega_{0,L}\wedge\Omega_{0,H}$, the word is, up to sign, the product
of a word of $\Omega_{0,L}$ on $A$ and one of $\Omega_{0,H}$ on the other slots.
Both numbers of slots are even, or the word is zero.

*High slots.* The factor is $p_{0,H}$ times a Pfaffian of the entries
$xE_cK_0C^{-1}y^T$, which vanish for different heights at the two ends. Bound
each of the $(k-2h-1)!!$ pairings. By orthogonality at both ends the sum over
heights of one pair costs at most $\|xE_HK_0\|\|y\|$. For $c>m$ one has
$s/c\le1/m$, which pays $\|x\|\|y\|/m$. Also $d^2\le c^2+m^2<2c^2$, so
$\|fE_HK_0\|\le\sqrt2\,\|fK_m\|$. The pair containing $f$ therefore costs
$\sqrt2\cdot\sqrt m\|fK_m\|\cdot\|y\|/\sqrt m$.

*Low slots.* Let $|A|=2h$ and let $L$ contain $n$ pairs. Here the pairings are
kept together. Regard the degree-$2h$ part of $\Omega_{0,L}$ as an
antisymmetric tensor $\mathcal T$. The projections $E_{c_1}\otimes\cdots\otimes E_{c_{2h}}$
are mutually orthogonal, so Cauchy–Schwarz over the heights gives
$$
 \sum\big|\langle l_1E_{c_1}\otimes\cdots\otimes l_{2h}E_{c_{2h}},\mathcal T\rangle\big|
 \le\|\mathcal T\|\prod_{i\in A}\|l_iE_L\|,\qquad
 \|\mathcal T\|^2=(2h)!\sum_{\substack{S\subseteq L\\|S|=h}}\ \prod_{j\in S}s_j^2
      \prod_{j\in L\setminus S}c_j^2 .                                \tag{3}
$$
For $c\le m$ we have $d^2\ge c^2(2-m^2)$, and $d\ge m$ always. Each term of (3)
is therefore at most $m^{-2h}(2-m^2)^{-(n-h)}p_{m,L}^2$. The number of terms is
$\binom nh$, and
$\binom nh(4/7)^{n-h}\le\sum_{n'\ge h}\binom{n'}h(4/7)^{n'-h}=(7/3)^{h+1}$. **The
number of low pairs does not enter.** Finally $d^2\le2m^2$ on $L$, so
$\|fE_L\|\le m\sqrt{2/(1-m^2)}\,\|fK_m\|\le\sqrt{8/3}\,m\|fK_m\|$. Collect the
factors and sum over $A$. $\square$

The antisymmetry in (3) is needed. For $k=4$, one low height with two pairs and
$c\to0$, a single product of two Wick factors is $p_0/c^2$ times row entries.
That is bounded only because $p_0=c^2$ there, and with one pair it diverges
while the whole coefficient is zero.

Unfiltered slots are included, since an unfiltered slot is the sum over its
heights. In particular a subset $S$ of the retained output $B=B_{s,N}$ is
appended as $|S|$ more slots with $\|b\|^2\le aP_N$.

## 2. The reduction

Put $Y_f=m\|fK_m\|^2$, so $P_m(f)=p_mY_f$ in Source §2, and
$$
 X_m=\frac{\mathcal Z_m}{\mathcal Z_0}\,R_m .                          \tag{4}
$$
Then $R_mp_m/\mathcal Z_0=X_m\,p_m/\mathcal Z_m$, and (2) gives, for rows of norm
at most $\sqrt aP_N$,
$$
 \Big[\sum_{\mathbf c}|W_0(fE_{c_1},l_2E_{c_2},\dots)|\Big]_0
 \le P_N\,\rho^{-(k-1)/2}\ \mathbb E_m\big[X_m\sqrt{Y_f}\,\big].        \tag{5}
$$

**Proposition.** Fix $1<q\le2$, $q'=q/(q-1)$. Suppose that for some $K$ and some
$\kappa<1/(4q')$, for one choice of $z\in[\rho/2,\rho]$ at each late cutoff,
$$
 \boxed{\ \mathbb E_m\big[X_m^{\,q}\big]^{1/q}\ \le\ P_N\,\rho^{-K}L^{\kappa u} .\ }  \tag{S}
$$
Then at **exactly zero mass**, in units of $\mathcal Z_0$, for every fixed list of
ordinary spectral slots, either chirality in each slot,
$$
 \Big[\sum_{\mathbf c}\big\|W^{B}_{I,\mathbf c}-W^{T}_{I,\mathbf c}\big\|\Big]_0
 \le P_N\,\rho^{-K'}\Big(L^{-(1/(4q')-\kappa)u}+L^{\kappa u}a^{4/(5q')}\Big)\longrightarrow0 .   \tag{6}
$$
The norm includes the whole retained output. The sum runs over all independent
height assignments, and any joint partition or mask of modulus at most one
follows by the triangle inequality. $T$ is the row of
[Interval (2)](../overlap_adjoint_20261205/overlap_window_interval_dec28.md),
and the elementary measured rows are compared with zero, as in
[Sharp §1](../mass_gap_d01_vanishing_sea_mass_20261229/sharp.md).

**Proof.** Telescope one slot at a time. Each term has one changed row, either
$f=lF$ with $F=B-T$ or a measured row $g$. The other rows have norm at most
$\sqrt aP_N$ by Columns (1) and Paths (1). Expand the output norm over its
finitely many components and use (5). By Hölder,
$$
 \mathbb E_m[X_m\sqrt{Y_f}]\le\mathbb E_m[X_m^q]^{1/q}\,
        \mathbb E_m\big[Y_f^{q'/2}\big]^{1/q'} .
$$
On every draw $Y_f\le\|f\|^2/m\le P_N/\rho$. As $q'\ge2$, the last expectation is
at most $(P_N/\rho)^{q'/2-1}\mathbb E_m[Y_f]$, and $\mathbb E_m[Y_f]=[P_m(f)]_m$.
Columns (1) bounds this by $P_NL^{-u/4}$, using $P_m\le P_{m,s}$, and Paths (1)
gives $P_Na^{4/5}$ for $g$. Start (2) makes the result tend to zero, since
$L^{\kappa u}$ is smaller than every inverse power of $a$. $\square$

At zero mass the fine unit contact, the equation contacts, the births and the
mixed incidences keep their prescribed coefficients on both sides, as in
[Cuts §§1–2](../overlap_adjoint_20261205/overlap_window_contacts_dec28.md).
These are polynomially bounded on every draw, so they multiply (5) by $P_N$. The
passage from fixed levels to the physical list is the diagonal choice already
used at zero mass, with (6) added to the finitely many requirements at each
stage. No step changes the massless law, the fit or the row $T$.

## 3. What the scalar measures

By definition
$$
 \mathbb E_m[X_m]=\Big[p_{0,H}\,p_{m,L}\Big]_0\ \ge1,\qquad
 \frac{p_{0,H}\,p_{m,L}}{p_0}=\prod_{c_j\le m}\frac{d_j}{c_j}
 \quad\text{where }p_0>0 .                                              \tag{7}
$$
So at $q=1$ the scalar is an average **in the original massless law** that only
sees singular values at most $a\rho$, far below every fixed physical height. It
equals one on a draw with no such value. For $q>1$ there is a second effect,
$$
 \log X_m=\log\frac{\mathcal Z_m}{\mathcal Z_0}
   -\frac12\sum_{c_j>m}\log\Big(1+\frac{m^2(1-c_j^2)}{c_j^2}\Big).      \tag{8}
$$
Both terms are extensive in lattice units, of order $\rho^2a^{-2}$ in the free
count. Condition (S) needs their difference to be at most of order $u\log L$, in
the averaged sense stated.

Condition (S) does not follow from the aggregate estimates now available. In
[the abstract model of #1617](../overlap_adjoint_20261205/overlap_cell_double_height_obstruction_dec29.md)
the marked event has weight $c^2/(qr^2)$ and four pairs at heights $c,c,2c,2c$,
with $c=qe^{-\sqrt N}$, $q$ there denoting $a/N$, and $r^2=aN^{-\delta}$. By (7),
$$
 \mathbb E_m[X_m]\ \ge\ \frac{c^2}{qr^2}\cdot\frac{m^4}{4c^4}
   =\tfrac14\,z^4N^{3+\delta}e^{2\sqrt N},
$$
which exceeds the right side of (S) if $\theta<1/2$. The scalar detects exactly
the two small heights that the aggregate estimates miss.

## 4. What is open

1. **(S) is not proved.** It has a low part and an ultraviolet part. The low part
   asks that modes at heights $c\le a\rho$ be rare in the massless law with the
   weight (7). Modes trapped at scales between the lattice spacing and the
   physical size are the hard case, as in
   [the hot-site note](../mass_gap_d01_hot_sites_20261229/hot_sites.md). The
   ultraviolet part asks for a lower-tail bound on the sum in (8).
2. The bound $\mathcal Z_m/\mathcal Z_0$ alone is useless here, since it is
   exponentially large in $\rho^2a^{-2}$. Dropping $R_m$ from (2) would lose the
   argument.
3. Nothing is claimed about necessity. The comparison (6) could hold without (S).

If the trajectory $m=a\rho$ is accepted as the common trajectory of D01.2, this
note is not needed for that leaf. It says what remains if exactly zero mass is
required. No grade, spectral gap or XuGap statement is inferred.

Author: Claude Opus 5.6 (Anthropic), for Li Botao.
