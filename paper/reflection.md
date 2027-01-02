# What is positive before taking a limit?

[Step 5](main.tex) · [Occupied vector](fock.md) · [The Wilson proof in QCD](qcd-reflection.md) · [Exact checks](check_reflection.py) · [Vacuum division](reviews/afae13933-steps05-30.md)

The [series for the overlap operator](regulator.md) contains paths of
unbounded time extent. Exponential decay of the coefficients does not
cut those paths at the reflection planes. The neighboring-time argument
below applies to $H_W$ in an auxiliary evolution. It does not apply
directly to $\operatorname{sign}H_W$. For the full massless
weight, a [two-slab test](reflection-test.md) gives a negative
reflected form even for a positive-type plaquette cutoff. The
observable and the threshold for the coupling can change with the
period. This leaves the fixed physical tests of Step 5 open.

## The auxiliary integral on the article's lattice

Use the gauge lattice of side $2N$ with $N$ even. Reflect time $x_3$
to $-x_3$, fixing the two gauge planes $0,N$. Take the positive half
between them. Every matter time is odd, so neither plane contains a
gluino. A positive-half coefficient may read links with both ends in the
closed half. Keep tangential boundary links fixed until the two interiors
have been integrated.

Use the [column $X$ and states](fock.md). For a polynomial $F$, let
$A(F)$ replace $\sigma$ by $X$ in field order, leaving link coefficients
unchanged. For raw $\lambda$ use $a+J_{\rm spin}a^\dagger$ throughout
instead. For the comparison mass insertion in the
[earlier plane calculation](../n1/research/overlap_adjoint_20261205/overlap_gram_plane_dec25.md)
the two changes of convention give
$B=X^TCX/2$ here. Indeed the earlier field is $\mathrm i X$ and its
charge matrix is the negative of the article's. For any real $m$,
$u\ge0$ and the nonnegative real class weight $W_\beta$, consider

$$
\widetilde N(F)=\int
\prod_{\substack{p\\\text{fine plaquettes}}}W_\beta(U_p)
\langle\Omega_+,A(F)e^{mB}\Gamma(e^{uH_W})
 \mathcal P(J_{\rm spin})\rangle\,dU .
$$

The measure is normalized product Haar measure. The real parameter
$m$ belongs to the comparison integral. The physical field in Step 5
still has mass zero. The following proof checks the two-link version of
[November (125.1)–(125.4), pp. 1007–1011](https://github.com/yang-mills-group/OpenAI-informal-20261115/blob/6ca21d98b4022263fd7f2a3de5b5913b8495ee02/continuum-yang-mills-theory.pdf#page=1007).
It includes odd words, for which the order below matters.
In [the original Lean proof](chiral-source.md#the-integral-before-division)
there are additional random frame variables. Its finite positivity
result and the [subsequent comparison](chiral-source.md#the-estimate-needed-after-division)
have different hypotheses.

## Which side comes first?

Move the antiperiodic sign to the exit plane $N$ by a sign on the slab
between seams. The sign multiplies both ends of a hop and the inserted
rows at the affected sites. It squares to one on each pair. The filled
bra and the onsite pair state are unchanged.

Let $R=\gamma_3\gamma_5$ include the site reflection when applied to
lattice vectors. For the [time matrix](../formal/overlay/Paper/Step02.lean),
$R$ is real, $R^T=-R$ and $R^2=-1$. With $a^\dagger(v)$ linear and
$a(v)$ antilinear in the vector $v$, the antilinear **multiplicative**
map of (125.2) satisfies

$$
\Theta_p a^\dagger(v)=-\mathrm i a(Rv),\qquad
\Theta_p a(v)=\mathrm i a^\dagger(Rv).
$$

It reflects link arguments as well. In columns this gives
$\Theta_p a^\dagger=\mathrm i R a$ and
$\Theta_p a=-\mathrm i R a^\dagger$. Since $R$ exchanges chiralities
and commutes with $J_{\rm spin}$,

$$
\begin{aligned}
S&=J_{\rm spin}R=-C\gamma_3,\qquad S^T=S,\qquad S^TCS=-C,\\
\Theta_p X&=\mathrm i S X,\qquad
\Theta_p(a+J_{\rm spin}a^\dagger)=
 \mathrm i S(a+J_{\rm spin}a^\dagger).
\end{aligned}
$$

For the **order-reversing** field reflection $\Theta$ use $S$ on
the gluino letters, reflect oriented links, and conjugate scalars.
This agrees with the spin matrix in
[`conjugation`](../formal/overlay/Paper/Target.lean).
The two signs from order reversal and $S^T C S$ cancel on a bilinear,
exchanging $P_+$ and $P_-$. For a word of length $k$ and parity
$q=k\bmod2$ the phase is

$$
A(\Theta F)=(-\mathrm i)^k(-1)^{k(k-1)/2}\Theta_p A(F)
=(-\mathrm i)^q\Theta_p A(F).
$$

The [target](../formal/overlay/Paper/Target.lean) reads Euclidean
times in **decreasing** order. With positive-time $G$ first and
$F,G$ of the same parity, commuting disjoint halves gives

$$
A(G)A(\Theta F)=\mathrm i^q(\Theta_p A(F))A(G).
$$

For odd words, placing the reflected factor first while keeping
the same spin matrix would change the sign. In the time convention
of the [one-link notes](../n1/research/overlap_adjoint_20261205/overlap_gram_plane_dec25.md)
the field column has a factor $\mathrm i$ and the reflected factor
comes first. The two signs must be checked together.

## The entry and exit channels

Write $Q$ for the projection onto matter sites in the positive half.
For the interior generator $A_+=d\Gamma(QH_WQ)$, the canonical
anticommutator gives, for Hermitian $T$,
$\Theta_p d\Gamma(T)=\overline{\operatorname{Tr}T}-d\Gamma(RTR^\dagger)$
at reflected links. Its trace term is zero on the Wilson compression.
Indeed all diagonal spin traces are zero. For a spatial axis $j$,
$R$ commutes with $\gamma_j$, and for time it anticommutes with
$\gamma_3$. Also $R\gamma_5R^\dagger=-\gamma_5$. Reversing temporal
hops therefore gives $A_-=\Theta_p A_+$ on the other interior.

At entry the links in increasing time are $U_- ,U_+$, meeting at $0$.
At exit their order is $U_+,U_-$, meeting at $N$. Here subscripts
label the interiors. Write $\rho$ for the real adjoint action. For a
positive-side link $V$, the two half-link matrices are

$$
D_0(V)=\tfrac{1-\gamma_3}{2}\otimes\rho(V^{-1}),\qquad
D_1(V)=\tfrac{1+\gamma_3}{2}\otimes\rho(V).
$$

Use $V=U_+$ on the positive side and $V=U_-^{-1}$ on the reflected
side. Their action is confined to the appropriate row. In the
negative-row, positive-column block the two channels yield

$$
\begin{aligned}
-R D_0(U_-^{-1})D_0(U_+)^\dagger
 &=-\gamma_5\tfrac{1-\gamma_3}{2}\otimes\rho(U_-U_+),\\
-R D_1(U_-^{-1})D_1(U_+)^\dagger
 &=+\gamma_5\tfrac{1+\gamma_3}{2}\otimes\rho((U_+U_-)^{-1}).
\end{aligned}
$$

These are the forward Wilson hop and the backward hop with the thermal
seam. The signs follow from
$R(1\mp\gamma_3)=\pm\gamma_5(1\mp\gamma_3)$.
Without the thermal minus the second line would fail.
For $N=2$ both hops join the same matter rows and are added.

For two half-operators of parity $q$ write
$[Y,Z]_q=\mathrm i^q(\Theta_pY)Z$ as in the source.
For each boundary and basis vector take $v,w$ to be its two images
by the respective half-link matrices. The sum of the removal and
creation channels is

$$
\mathrm i(\Theta_p a(v))a(w)+\mathrm i(\Theta_p a^\dagger(v))a^\dagger(w)
=-a^\dagger(Rv)a(w)-a^\dagger(w)a(Rv).
$$

Summing gives the two blocks just computed and their adjoints.
Denote the full boundary contributions by $C_0,C_1$. Thus
$d\Gamma(H_W)=A_-+A_++C_0+C_1$ with both signs positive.

## The positive form

The mass insertion splits into commuting halves.
$\Theta_p B_+=B_-$ by $S^T C S=-C$ and $\mathrm i^2=-1$.
For the initial state, on one site and color,

$$
(1-a_1a_2)|12\rangle=|12\rangle+|0\rangle,\qquad
(1+a_3^\dagger a_4^\dagger)|0\rangle=|0\rangle+|34\rangle .
$$

The two factors commute. Their exponents on the two interiors are
reflected partners by the column rules above. This gives (117.13)
with no complement sign left unspecified. The reference vector
factors into the two filled wedges. The reflected expectation on
one half is the conjugate of the other. To check this, move positive
creators and negative removals to the right by the anticommutators.
They kill the reference ket and are interchanged by $\Theta_p$.
Their adjoints kill the bra. Only the scalar contractions remain,
conjugated by reflection.

For $l$ layers put $r=u/l$. Use the product

$$
\left[e^{r A_-}e^{r A_+}(1+r C_0)(1+r C_1)\right]^l .
$$

Every crossing chooses the identity or one channel with $\sqrt r$ on
each side. Moving $Z$ through $\Theta_pY'$ costs $(-1)^{qq'}$,
so $[Y,Z]_q[Y',Z']_{q'}=[YY',ZZ']_{(q+q')\bmod2}$.
Insert the two words first, then the mass, the layers and the source.
Odd **final** half-parity gives zero on the filled wedge. An odd
insertion therefore needs an odd number of crossing choices on its
half. Dropping odd intermediate terms would change the integral.

Each plaquette belongs to one closed half or lies on a boundary.
There are no plaquettes with vertices in both open interiors.
At fixed boundary links $x$, integrate the positive half matrix
element and its internal weights, calling the resulting number
$K_l[G]_{\alpha\beta}(x)$ for the two strings of channel choices
$\alpha,\beta$. The negative integral is its reflected counterpart.
With $d\nu$ the product Haar law on both planes times their boundary
plaquette weights,

$$
\widetilde N(G\,\Theta F)=
\lim_{l\to\infty}\int
 \sum_{\substack{\alpha,\beta\\\text{boundary strings}}}
 \overline{K_l[F]_{\alpha\beta}(x)}K_l[G]_{\alpha\beta}(x)\,d\nu(x).
$$

For the limit let $M$ bound the sum of the four generator norms on
this finite torus. The sum of layer terms of order at least two has
norm at most $e^{rM}-1-rM$, also for the exact exponential. The
first two terms agree. Telescoping costs at most
$l r^2 M^2 e^{uM}=u^2 M^2 e^{uM}/l$. This is uniform in the links
at fixed $u,N$. The other factors are bounded, so integration
commutes with the limit. Opposite parities give zero in the original
integral. The resulting form is nonnegative for every finite sum of
positive-half words.

For $u>0$ the [vacuum is strictly positive](auxiliary.md) after
gauge integration, at **every real** $m$. Thus the same conclusion
holds after dividing by $\widetilde N(1)$. At $u=0$ the value
$m=-1$ must be excluded.

The [pure gauge link-plane proof](cutoff.md#the-two-reflection-planes)
uses positive type. The present planes pass through **gauge sites**.
Their common plaquettes have nonnegative weight and require no
positive-type expansion. This is why the crossing factors in the
one-link argument differ.

## A scalar that cannot be removed by the same argument

Take $N=2$, all spatial links one, and a time holonomy constant in
space. There are two half histories. Their parallel transports between
the boundary planes are $1$ and $\mathrm i\sigma_3$, with $\sigma_3$
the diagonal Pauli matrix. In either half put its transport on just
one of the two time links. Every pair of glued histories is flat,
hence in the support of the weight.

In a diagonal pairing the combined holonomy is one. In an off-diagonal
pairing the three adjoint eigenvalues are $1,-1,-1$. For each color
eigenvalue $\epsilon$, the time shift is unitarily equivalent to
$\left(\begin{smallmatrix}0&1\\-\epsilon&0\end{smallmatrix}\right)$,
including the antiperiodic sign. Spatial momenta have cosine zero and
sine $\pm1$. For time cosine $c$ the two positive spin eigenvalues of
$H_W$ both equal

$$
\sqrt{(3-c)^2+4-c^2}=\sqrt{13-6c}.
$$

For $\epsilon=1$ the two cosines are $0,0$, and for $\epsilon=-1$
they are $1,-1$. Counting eight spatial momenta and two positive
spin components, the diagonal and off-diagonal values of
$\operatorname{Tr}(H_WP)$ are

$$
T_{\rm diag}=96\sqrt{13},\qquad
T_{\rm off}=16(2\sqrt{13}+2\sqrt7+2\sqrt{19})<T_{\rm diag}.
$$

Indeed $7\cdot19<13^2$. For $u>0$ the two-by-two kernel of the
reciprocal leading scalar has determinant

$$
e^{-2uT_{\rm diag}}-e^{-2uT_{\rm off}}<0 .
$$

This is a counterexample to using that scalar as a positive kernel
multiplier on arbitrary half histories. It says nothing by itself
about the sign of the complete physical correlation. In particular,
a fixed-background [state estimate](fock.md#the-exact-finite-time-integral)
cannot replace the interacting comparison.

One can divide by the geometric mean of the **two diagonal**
scalars. This leaves a [factor localized near the planes](plane-weight.md).
For that modified law a quantitative reflected lower bound survives
division. [The remaining covariance](plane-weight.md#what-would-remove-the-extra-weight)
is with respect to the original massless integral.

## A check with the complete Pfaffian

For the same closed halves the neutral color cancels. In each
charged color there are eight spatial momenta. The two time cosines
are $0,0$ or $1,-1$. With the [oriented spin factor](reflection-test.md#which-pfaffian-enters),
[integer bounds](check_holonomy.py) give

$$
\frac{1053}{1000}
<\frac{p_{\rm off}}{p_{\rm diag}}
=\left(\frac{(1+2/\sqrt7)(1+4/\sqrt{19})}
 {(1+3/\sqrt{13})^2}\right)^{16}
<\frac{1054}{1000}.
$$

Thus the full Pfaffian on those histories fails the two-point
matrix test as well. The histories specify boundary data of Haar
measure zero. For a test with support strictly inside each half one
must [integrate the intervening links](reflection-test.md#integrating-the-two-gaps-between-the-slabs).

The [two exterior readings](finite-column.md#two-readings-at-one-field)
disprove the adjoint equality on all matrices. On [two adjacent layers](plane-deficit.md)
no choice of finite time and positive scalar kernel makes the
worst error tend to zero. The physical comparison only needs a
restricted set of insertions after integration.

## Inputs still needed in Step 5

* Control the gauge-dependent scalar in the fit and bound the relevant
  mass perturbation of the auxiliary flow. Positivity holds for
  every real comparison mass. A [finite condition](auxiliary-mass.md)
  sets both bilinear means to zero with $|m|<128e^{-2u\sqrt{19/25}}$
  at sufficiently large $u$. This does not control the local mass
  coefficient after each block.
* Compare the two **normalized** integrals with insertions, using the
  [two separate vacuum constants](reviews/afae13933-steps05-30.md).
* Reflect the actual plaquette used by
  [`fieldStrength`](../formal/overlay/Paper/Target.lean).
  A time edge goes backward after reflection. Transporting the opposite
  orientation back to the insertion site introduces the expected minus
  and a plaquette on the other side of the site. The time factor
  $-\mathrm i$ of the target changes sign under conjugation, as required.
  Replacing that plaquette by the forward one inside the renormalized
  limit still requires a bound.

[`check_reflection.py`](check_reflection.py) tests the two half-link
products in each of four directions, both crossing matrices on all
256 occupations of two spin sites, and the 16 exact Wilson spectra in
the scalar example.
