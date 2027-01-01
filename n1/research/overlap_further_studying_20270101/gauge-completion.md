# Absolute bounds and positivity of the physical comparison rows

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. We check the flat and path hypotheses of
[Windows](window-floor.md) and [Remote response](remote-response.md)
on the fixed overlap history. Use the same smoothing index $J\ge6$,
fixed noise $\kappa$, odd side $L$ and faithful fundamental gauge
representation throughout. We verify the row choices in
[the fixed manuscript, equations (8.20), (8.29), (8.33)](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf).
The calculation below uses the diagonal recursion proved in
[Gauge rows §§1–4](../overlap_adjoint_20261205/overlap_gauge_rows_dec25.md).
We use a real quadratic bound at the origin before constructing
the complementary square. In particular its positivity constant
can be chosen without a bound for a two-sided division operator.
This verification concerns the unscaled real gauge rows. It has
no mass hypothesis, no use of vacuum saturation and no assumption
on the continuum realization of the supersymmetry relations.

## 1. The dual column from the diagonal recursion

Write $d,d_2,d_3$ for forward exterior differences on one-, two-
and three-forms, $q$ for the gradient symbol, and primes for
the output. Analytic adjoints use transposition and momentum
reversal of real kernels. Use coarse momentum $p$, aliases
$k_l=(p+2\pi l)/L$ and the abbreviations
\[
 s=\Delta,\quad G=D_s,\quad B_i=sG_i,\quad h=e,\quad
 \rho=s^2h,\quad H_{ij}=1/(B_iB_j h)\quad(i<j).
\]
Here $\Delta,e$ are (7)–(9) of Gauge rows at the corresponding
depth, and $D_s$ denotes the level covariance there (the level
index on $D$ is separate from our scalar $s$). Thus $B_i,h$
and their inverses are bounded analytic on a fixed small complex
cube by Lemma 4, and positive with uniform lower limits on its
real part. Also $\rho=q^*G^{-1}q$, $K=d^*Hd$ and
$KG=1-G^{-1}q\rho^{-1}q^*$ off the pole. The product
$B_i B_j h=G_i G_j\rho$ gives periodicity on real overlaps,
hence on complex overlaps by continuation. All constants here
may depend on $J,\kappa$.

Let $b_l$ be the $J$-fold box factor and $E_i$ the length-$L$
line sum on alias $l$. Define diagonal bond and plaquette filters
$F_i=b_l E_i$, $P_{ij}=b_l E_i E_j$, so $P d_l=d' F$
and $F q_l=b_l q'$. On real $p\ne0$ form
\[
 \Pi=H'd'G'd'^*,\qquad
 Y_l=L^{-4} b_l b_l^*\,\rho'/\rho_l,\qquad
 T_l=L^{-4}\{ H_l d_l G_l F^* d'^*+Y_l P^*(1-\Pi)\}.               \tag{1}
\]
Since $K' G'$ acts identically on $q'^\perp$ and $G'K'$
differs from $1$ by a gradient, $d'^*(1-\Pi)=0$ and
$(1-\Pi)H'd'=0$. Taking $d_l^*$ of (1), the second term
vanishes by the filter identity, and the first is
$L^{-4} F^* d'^*$ by $q_l^* F^* d'^*=0$. Thus
\[
                   T^*d=d' Q_1,\qquad T H'd'=H d A.                 \tag{2}
\]
The second computation is given in Remote response §2.
Adjoints joining aliases use physical counting, hence the
$L^4$ canceling the one in $d_l^*T_l$.

Here is a direct bound on the **whole** column. Put
$w_l=\prod_i(1+|l_i|)^{-J}$. On a complex neighborhood of
the real momentum cube of width independent of $L$,
\[
                         |T_l|\le C L^{-2}w_l .                      \tag{3}
\]
For $l\ne0$ the constituent bounds are
\[
 |d_l|\le C(1+|l|)/L,\quad
 |G_l|\le C L^2/(1+|l|)^2,\quad
 |\rho_l^{-1}|\le C L^4/(1+|l|)^4,\quad
 |F|+L^{-1}|P|\le C L w_l.
\]
Indeed $s_l$ is the accumulated squared sine denominator.
Applying the sine estimate of Lemma 3 to
$M\sin((p+2\pi l)/(2LM))$ with accumulated width $M$ gives
$|s_l|\ge c(1+|l|)^2/L^2$. The real estimate follows from
the linear lower bound on sine up to $\pi/2$ and the complex
error is at most $C\|\Im p\|(1+|l|)/L^2$ by differentiation.
In $Y_l(1-\Pi)$ use
$\rho'(1-\Pi)=h'(s'^2-s'H'd'B'd'^*)$ with diagonal $B'$.
It has no pole. This proves (3) for those aliases, and they
vanish at $p=0$ since $b_l(0)=0$.

For $l=0$ split $G'=L^{-4} F G_0 F^*+R$, where the nonprincipal
sum and noise give bounded analytic $R$ by the same estimates.
Now $s_0=s'/L^2$, $B'_i=L^{-2}F_i F_i^* B_{0,i}+s'R_i$,
$Y_0=b_0 b_0^*h'/h_0$, and $P^{-1}$ is analytic of size
$C L^{-2}$. Entrywise,
\[
 \frac{(L^{-4}Y_0P^*H'P)_{ij}}{H_{0,ij}}
       =(1-s'R_i/B'_i)(1-s'R_j/B'_j)
\]
where the subscript denotes the diagonal on the $ij$ face.
So $D=(H_0-L^{-4}Y_0P^*H'P)/s'$ is bounded analytic even
on the complex zero set. Substitute $d_0=P^{-1}d'F$
(the subscript here is the alias) in (1) to obtain
\[
 T_0=L^{-4}Y_0 P^*+(D P^{-1}d'B'- H_0 P^{-1}d'R)d'^* .
\]
This proves (3) including the origin, where $T_0=L^{-2}1$.
All identities extend since alias reindexing on the real
overlaps preserves each residue sum. In particular (2)
also holds on arbitrary admitted periods.

For a fixed fine residue the absolute sum of (3) times the
bounded residue phases is $C L^{-2}$, including on the smaller
complex cube. Fourier contour displacement therefore bounds
the exponential row sum in coarse units by $C L^{-2}$.
The column bound is $C L^2$ after summing residues. The
cell operator norm from a coarse fiber into all fine residues
is $C$ by the square sum with factor $L^4$. The same holds
on a smaller strip, including for any fixed number of coarse
momentum derivatives by Cauchy. One more fine difference has
cell norm $C/L$ by summing $(1+|l|)w_l$. A bounded
translation of a face origin changes these bounds only by
a fixed constant.

## 2. A real estimate for the deficit

Use counting adjoints and put
\[
 Z=H'^{-1}-T^* H^{-1}T-\kappa^{-1}d'd'^*,\quad
 U=d'_2 H'^{-1},\quad V=d_2 H^{-1}T .
\]
Equations (2) and $Q_1 A=1-\kappa^{-1}K'$ imply
$Z H'd'=0$ and $V H'd'=0$. At zero, (3) with its specified
values and $H(0)=H'(0)=1$ give $Z(0)=V(0)=0$.
In fact $Z(p)=O(|p|^2)$ uniformly. To see the missing linear
term, reflect all four axes. The two-form representation at
$p=0$ is the identity, since two orientation reversals occur.
Away from zero it additionally translates each face origin
by its own axes, giving diagonal phase factors. The filters
intertwine this reflection since the box is centered and
inverting a forward line sum translates it by $1-L$ in its
axis. The exterior difference intertwines it by the same
single-edge rule. Every diagonal metric is even, $Y_l$ is
carried to $Y_{-l}$, and (1) therefore intertwines the whole
reflection. In the product defining $Z$ the fine changes
cancel. Differentiate the reflected identity for $Z(-p)$ at
zero. Derivatives of the coarse phases multiply $Z(0)=0$,
so each first derivative is its own negative. The uniform
second derivative bound follows from §1. Similarly
$\|V(p)\|_{\rm cell}\le C |p|/L$ by its strip bound and zero
value. In this last estimate $d_2 H^{-1}T$ has the same
additional factor $1/L$ as a fine difference by the alias
bound on $H^{-1}$.

At real $p\ne0$, wedge by $q'$ on two-forms has kernel
$\operatorname{ran} d'$ and equals $|q'|$ times an isometry
on the orthogonal complement, by taking the first basis
vector parallel to $q'$. Hence
\[
 \operatorname{dist}(u,\operatorname{ran} H'd')
       \le C |q'|^{-1}|Uu| .
\]
Apply the Taylor estimates to the orthogonal remainder of
$u$ off this range, using self-adjointness for $Z$. Since
$|q'|\ge c|p|$ on the real cube, including the zero case
separately we have
\[
    |(u,Zu)|\le C_1 |Uu|^2,\qquad
    \|Vu\|_{\rm cell}^2\le C_2 L^{-2}|Uu|^2 .                        \tag{4}
\]
Choose the completion constant $\sigma\ge C_1+2$ and then
$L^2\ge\sigma C_2$. This uses exactly the freedom in (8.29)
at fixed smoothing index, enlarging lower thresholds if
necessary. Define
\[
 \widetilde H^{-1}=H^{-1}+\sigma H^{-1}d_2^*d_2H^{-1}
\]
at both levels. Uniform real ellipticity and analytic bounds
on a smaller strip follow from those of $H$, by the Neumann
series around the real values. Multiplication shows
$\widetilde H d=H d$. With both metrics replaced the deficit
is $Z_*=Z+\sigma U^*U-\sigma V^*V$, so (4) gives $Z_*\ge U^*U$.
Thus $F_*=\widetilde H' Z_* \widetilde H'$ kills $d'$ and
satisfies
\[
                   F_*\ge c\, d_2'^* d'_2 .
\]
Indeed $(1+\sigma d'_2 H'^{-1}d_2'^*) U\widetilde H'=d'_2$
and the first factor has bounded norm.

## 3. Constructing the analytic square

Here are details to ensure no singular Fourier projector has
been used as a transported row. Use the absolute Laurent norm
with weight $\exp(\eta\sum |n_i|)$, initially finite at a smaller
width by §1. For contraction $\iota$ by $(z_i-1)_i$, $z_i=e^{ip_i}$,
let $P_i$ set $z_i=1$ and discard exterior terms containing
the $i$th basis vector. Define
\[
     h_i u=e_i\wedge\frac{u-u|_{z_i=1}}{z_i-1},\qquad
     h=\sum_i P_1\cdots P_{i-1} h_i .
\]
Then $\iota h_i+h_i\iota=1-P_i$ by separating terms containing
$e_i$. The other coordinate contractions anticommute with $h_i$
and each $P_j$ commutes with $\iota$. Summing yields
$\iota h+h\iota=1-\prod P_i$. The final product vanishes
on positive degrees. In a monomial of order $n$ division
creates at most $|n|$ terms with absolute exponents at most
$|n|$, so a fixed loss of width bounds $h$. Inverting the
variables gives the analogous formula for $z_i^{-1}-1$.

In tensor coordinates let $a$ contract the first argument
by $q'^*$ and $b$ the second by $q'$ in bilinear notation.
They commute and $aF_*=bF_*=0$. Denote the two homotopies
by $h_a,h_b$. Set $X=h_aF_*$, $Y=h_a b X$.
Then $aX=F_*$ and $aY=bX$, since $abX=0$. Now
$a b Y=0$ and $bY$ has first degree four, on which the
kernel of $a$ is zero by the homotopy. Thus $bY=0$.
Consequently
\[
                 C_3=h_b(X-a h_bY)
\]
satisfies $ab C_3=F_*$ since $b(X-a h_bY)=0$.
In other words $F_*=d_2'^* C_3 d'_2$. Average over adjoint,
ordinary reality and signed coordinate transforms. These
preserve the factorization by covariance, and the finitely
many face shifts preserve a common positive width.

The real lower bound holds on $\operatorname{ran}d'_2$.
At zero take limits along all real unit directions $n$,
obtaining the bound on $n\wedge\Lambda^2$. These subspaces
cover the complex three-forms in four dimensions. Given any
one of them take $n$ orthogonal to both parts of its Hodge
dual vector. Continuity with uniform derivative bounds yields
strict positivity near zero. Elsewhere add $\gamma d_3'^*d'_3$
to $C_3$. This changes no factorization. On the orthogonal
complement of $\operatorname{ran}d'_2$ the added operator
is $\gamma |q'|^2$ and the norm of the off-diagonal block
is bounded. Completing the square against half the lower
bound on $\operatorname{ran}d'_2$ gives a positive uniform
floor for large fixed $\gamma$. This construction uses only
constants fixed before $L$.

Choose $c_d$ strictly between zero and the uniform floor of
$\widetilde H$. The two square roots
$\ell=(\widetilde H-c_d)^{1/2}$ and $C_3^{1/2}$ are bounded
analytic in a smaller strip. For example take a fixed scalar
$\lambda$ above both real spectral upper bounds, and expand
$\sqrt{\lambda}(1-(1-W/\lambda))^{1/2}$ for each matrix $W$.
The norm of $1-W/\lambda$ is strictly below one on the
real cube and remains so after a uniform strip reduction.
This proves the absolute bounds for the square roots by
Fourier inversion.

## 4. What is used by the actual rows

Put $\mathcal J=(\sqrt{c_d}\,1,\ell)^t$ and use $M$ from
Remote response §2. Define
\[
 P'=\mathcal J'\widetilde H'^{-1}\mathcal J'^*,\qquad
 N=\binom{1-P'}{C_3^{1/2}d'_2\widetilde H'^{-1}\mathcal J'^*}.
\]
$P'$ is an orthogonal projection. Expanding the Gram matrices
and substituting $F_*$ gives, on the entire doubled space,
\[
 M^*M=P'-\mathcal J' Z_*\mathcal J'^*,\qquad
 N^*N=1-P'+\mathcal J' Z_*\mathcal J'^*.
\]
Also $\sqrt\kappa M_n^*=\mathcal J'd'$ and
$M_f^*\mathcal J d=\mathcal J'T^*d=\mathcal J'd'Q_r$
by (2) since $Q_r-Q_1$ is a gradient. In particular
\[
   M^*(\mathcal J d a,\sqrt\kappa(B-Q_r a))^t
                        =\mathcal J'd'B                             \tag{5}
\]
for independent fine and coarse one-forms. This identity
and the sum of the two Grams have different domains.

The same-level matrices have uniform absolute exponential
rows and columns in their native units. By §1 and multiplication
of absolute bounds $M_f$ has row $C L^{-2}$ and column
$C L^2$ in coarse units, and $M_n,N$ have bounds $C$.
Attach the prescribed paths on the cover before periodization.
Native paths have length at most a constant times one plus
native displacement, and mixed paths have the same bound
after dividing lengths by $L$ and using coarse displacement.
Face origins and cell residues cost bounded shifts in these
units. Hence the exponential estimates persist with path
length at a smaller rate. On real fields every transport
is isometric, also if several paths project to the same
endpoints. A cutoff at fine length $\lfloor r/10^5\rfloor$
therefore costs at most $C_L e^{-c_L r}$ at fixed $L$ with
any prescribed finite number of path moments. The Grams
and (5) have been proved before introducing those transports
and cutoffs. Their deviations after these operations must
still be estimated in the physical integrand.

## 5. Principal metric control

The prefactor of the divided difference in §1 is the
**incoming** $H_0$ at $p/L$. This matters in using the
[metric correction in the native audit](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/540e1006b828750e13bc30ce9f625988265ad956/n1/research/dot_actual_old_flat_wave_and_tag_source_20261231/B7-actual-old-stationary-and-selected-source-principal-dual-T-impact-erratum-dec31.md).
The [one-step check](test_np_completion.py) evaluates (1)
directly and by the regularized formula at $L=3,J=6$ with
bare input. It checks both equations (2), all aliases,
the deficit on weighted curls, a single-axis momentum and
four radii on an oblique ray. Substitution of $H'$ in the
divided term and omission of $L^4$ in the adjoint are
separate failing controls. These finite numerical checks
do not certify an implementation of the entire history.
