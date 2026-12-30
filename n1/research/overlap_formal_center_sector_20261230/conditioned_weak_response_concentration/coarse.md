# Spatial persistence of weak coincidence

Use KC = conditioned_kernel_curvature_concentration at
48d02c84725342207a30d78d77b8f49d644c28cc, in particular
KC/README and KC/probes (P1)–(P9). Keep the actual retained law
of $Y$ at the first node, all four AP signs, the same $B$ and
the same fixed removals. The argument uses deterministic
inequalities at each $Y$ before averaging. It needs no additional
control of the odds or the distribution of an exterior.

A large weak score requires **simultaneous** local trial spaces
of the two chiralities on at least nine tenths of scales in a range of polynomial
sizes. The opposite space has detectable mass in the original
small ball on *every* unit vector. The trial spaces have residual
of order inverse box size and small aggregate response to each
other, tested by a finite polynomial stencil. This gives a
bounded contribution on failure of the simultaneous test. The
probability of persistence itself is open.

## The finite test

Let $R=\lfloor\beta\rfloor$, $V=N^4$, and write $P_0^+$ for
the exact majority-kernel projection in $Y$, $M$ for opposite
chirality. Use quaternion dimensions and the real quaternion trace,
meaning half the complex dimensions and traces throughout,
also for products of positive operators. The conventions are as in KC/probes,
including both members of a Kramers pair in complex formulas.
With $r_+=\operatorname{rank}_{\mathbb H}P_0^+\ge r$, put
$\tau(z)=\operatorname{tr}_{\mathbb H}P_0^+(z,z)/r_+$.
For a site set $B$ let $C_B$ denote its coordinate projection
on spin and color. Use $C_s=C_{B_s(z)}$ for a graph ball and
$C_R$ at the original radius. Use the actual $a_{z,e}$ and
directions $v_i$ of KC/probes and all positive links with tails
in $B_R(z)$. Write $\partial_{ei}$ for their right derivatives.
The seed score at a.e. $x$ is
$$
 \mathcal W_{zx}=S_x-J_{zx},\qquad
 b(z,x)=\operatorname{Tr}_{\mathbb H} C_R \mathcal W_{zx},\qquad
 0\le b(z,x)\le 3|B_R|.
$$
Here $\mathcal W_{zx}$ is the remaining positive contraction,
with support projection given by the weak cut. The quantity
$b(z,x)$ also bounds the remaining score on any chosen spatial
subset by positivity. The two inputs from (P9) are
$$
 \|D \mathcal W_{zx}^{1/2}\|\le t,\qquad
 \sum_{e,i}a_{z,e}^2
 \|P_0^+(\partial_{ei}D)\mathcal W_{zx}^{1/2}f\|^2
       \le N^{-1/5}\|f\|^2 .                                      \tag{S1}
$$
Indeed $\mathcal W_{zx}$ is a positive contraction on the spectral
subspace of $D^\dagger D$ through $t^2$ on $M$, supported where
$H_{zx}<N^{-1/5}$ in (P9). The derivative statement follows
by testing the quadratic form of $H_{zx}$ there. We never
commute $\mathcal W_{zx}$ with $D$ or with a spatial restriction.
If testing only the part with all three high costs of KC,
one can keep the same $\mathcal W_{zx}$ and restrict the final sum.

For definiteness let
$$
 s_0=\lceil N^{49/50}\rceil,\qquad
 \mathcal S=\{s_0\,2^j:j\ge0,\ s_0\,2^j\le N^{99/100}\},\qquad
 L=|\mathcal S|\asymp\log N .
$$
These radii diverge with vanishing physical size. Use the
real-field polynomial $D_s$ obtained from the original signed
Wilson sign series for $D$ through series index $\lfloor s/32\rfloor$,
including the half factors and chirality. Its range is at most
$s/8$ eventually. All local tests below with input supported on
$B_{2s}(z)$ use only links in $B_{3s}(z)$ and the given spin signs,
apart from any external dependence of the supplied weights.
They do not use a hypothesized gap for a spliced configuration.

For $k\ge1$ real, call $s$ successful at $z$ if there exist a
majority-chirality unit vector $\varphi$ and an opposite quaternion
subspace $E$ of dimension at least $k/2$, all supported in
$B_{2s}(z)$, satisfying, for every unit $\psi\in E$,
$$
 \begin{split}
  \|D_s\varphi\|,\ \|D_s\psi\|&\le C_0/s,\\
  \|C_{s_0}\varphi\|&\ge c_0 N^{-1/20},\\
  \|C_R\psi\|&\ge c_0\sqrt{k}/R^2,\\
  \sum_{e,i}a_{z,e}^2
       \|\operatorname{proj}_{\varphi\mathbb H}
                        (\partial_{ei}D_s)\psi\|^2
      &\le N^{-2/25}.
 \end{split}                                                       \tag{S2}
$$
The residual is taken in the full output, including the boundary.
Constants $C_0$ sufficiently large and $c_0>0$ sufficiently
small are fixed below. In particular the test excludes a large
rank supplied solely by distant trial functions. A field with
zero weights can only use the first three tests. The fourth uses
exactly whichever response was estimated in KC. The existence
conditions are measurable by finite matrix operations and compact
optimization over unit vectors and orthonormal frames, taking
integer ranks by rounding up. If all coefficients are themselves
local, the test has no global matrix or spectral cutoff as input.

## Persistence and the bound on the actual mean

Outside a set of centers of $\tau$ mass $O(N^{-1/50})$ on
**each** field, for every $x$ under consideration and $k\ge1$,
$$
 b(z,x)\ge k\quad\Longrightarrow\quad
 \#\{s\in\mathcal S:\text{(S2) holds}\}\ge 9L/10 .                 \tag{S3}
$$
Let $p(k)$ be the true $E_m\sum_z\tau(z)$ measure of the
persistence event on the right. For a fixed $k$ the integral
of the weak score over the complementary roots and $0\le x\le1$
is at most $k+O(\beta^4N^{-1/50})$. On the whole law
$$
 E_m\sum_z\tau(z)\int_0^1 b(z,x)\,dx
 \le 1+\sum_{j=0}^{\lceil\log_2(3|B_R|)\rceil}2^j p(2^j)
                      +O(\beta^4N^{-1/50}).                       \tag{S4}
$$
Indeed on regular roots apply (S3) to each dyadic threshold
below the score. On the exceptional roots pay only the site cap.
For instance $p(2^j)\le C2^{-j}(1+j)^{-1-\epsilon}$ would suffice.
The tests may be intersected with other necessary high-cost
events, with adjusted constants when those events pertain
only to a spatially restricted portion. The estimate concerns
the actual weak remainder. The activated portion and the
cross term require their own bounds as in KC. A small probability
for (S2) at a subset of scales is usable without independence,
since for example $p(k)$ is bounded by $10/(9L)$ times the sum
of the single-scale marked probabilities.

## Proof

First, on each fixed field, partition the equal even torus into
coordinate boxes of graph diameter at most $s_0$ and count at
most $C V/s_0^4$ boxes. If $\tau(B_{s_0}(z))<N^{-1/10}$ the
box containing $z$ has mass less than that threshold. The total
$\tau$ mass of these centers is at most
$$
                 C V N^{-1/10}/s_0^4\le C N^{-1/50}.               \tag{S5}
$$
Take a center outside this exceptional set. This use of the
kernel law needs no spatial homogeneity.

### Initial restrictions and growth of local traces

Suppose $b=b(z,x)\ge k$. Take the maps $P_0^+$ and
$\mathcal W_{zx}^{1/2}$ on their natural domains. Restrict the first
to the right singular space of $C_{s_0}P_0^+$ with squared
values at least $\tau(B_{s_0}(z))/4$. Restrict the second to
the right singular space of $C_R \mathcal W_{zx}^{1/2}$ with squared
values at least $b/(12|B_R|)$. Denote the resulting maps by
$A_+,A_-$ and use Hilbert–Schmidt norms in quaternion units.
Both maps are contractions. The first seed has at most $r_+$
nonzero singular values, and the opposite seed at most
$3|B_R|$. The discarded squared values thus cost at most a
quarter of the respective seed traces. In particular
$$
 \begin{split}
 \|C_{s_0}A_+\|_2^2&\ge 3r_+\tau(B_{s_0}(z))/4,\qquad
               \|C_R A_-\|_2^2\ge 3 b/4,\\
 \|C_{s_0}A_+ f\|&\ge\tfrac12 N^{-1/20}\|f\|,\qquad
               \|C_R A_-g\|\ge c\sqrt b\, R^{-2}\|g\| .
 \end{split}                                                       \tag{S6}
$$
The vector inequalities hold on the respective restricted
domains. This compression at the seed is important. In
particular $\|D A_-\|_2\le C t R^2$ even when the whole soft
space has very large rank.

Write $T_s^\pm=\|C_s A_\pm\|_2^2$. These quantities are
nondecreasing and at most $r_+$ and $3|B_R|$, respectively.
For either sign call a scale good if $T_{2s}^\pm\le M T_s^\pm$.
For the plus sign at most
$\log(4N^{1/10}/3)/\log M$ scales can fail, by telescoping
from (S6). For the minus sign at most
$\log(4|B_R|/b)/\log M$ scales can fail. Since
$L=(1/100+o(1))\log_2 N$, a fixed large enough $M$ makes their
sum at most $L/10$ eventually, uniformly for $b\ge1$.
No direction in the original subspaces has to be an eigenvector
of a cutoff in another variable.

### Localizing on a good scale

Use A/marked_locality §§1–2 from the original main pin
2132234d97c878a75827fbc268fe8642d228f42d with
A = n1/research/overlap_adjoint_20261205. The real Wilson
gap and the convergent series give
$$
 \|D-D_s\|+\max_{e,i}\|\partial_{ei}(D-D_s)\|\le C e^{-c s}.
$$
For the derivative one may use Cauchy on its common complex
neighborhood with inverse backward hops as in KC/coarse.
Alternatively differentiate the series with its geometrically
decaying tail times a polynomial in the series index.
Every truncated sum has site blocks bounded by
$C e^{-c\,{\rm dist}(w,w')}$, since a path needs length at
least the separation. This includes the AP signs. Let $\zeta$
be the real site multiplier one on $B_s$, tapering linearly
to zero beyond $3s/2$. Then
$$
 \|[D_s,\zeta]\|\le C/s,\qquad
 [D_s,\zeta]=[D_s,\zeta]C_{2s},\qquad
 \partial_{ei}D_s=\zeta(\partial_{ei}D_s)\zeta
 \quad(e\in\mathcal L_z).
$$
For the first use the row and column sums with the Lipschitz
difference. For the second use the finite range of $D_s$.
For the third every derivative path touches the indicated
link and has length at most $s/8$, with $R+1+s/8<s$.
The derivative is that of the actual polynomial, without
differentiating the frame, the localization or any spectral
projection.

Set $X_\pm=\zeta A_\pm$. On a scale good for both signs,
$$
 \|X_\pm\|_2^2\ge T_s^\pm,\qquad
 \|D_s X_\pm\|_2^2\le C_M T_s^\pm/s^2.                            \tag{S7}
$$
Indeed the commutator costs $C\sqrt{T_{2s}^\pm}/s$. For the
plus side the remaining term costs $C e^{-cs}\sqrt{r_+}$
since $D A_+=0$, negligible by (S6). On the minus side the
cost is $C(t+e^{-cs})R^2$, which is $o(1/s)$ since
$s\le N^{99/100}$, $t=N^{-r/2+o(1)}$ and $r\ge2$.
Use $T_s^-\ge3/4$. These estimates would not follow by
bounding the entire soft space by its ambient dimension.

Compress $D_s^\dagger D_s$ to $\operatorname{ran} X_\pm$.
For the projection $Q_{\rm bad}$ there on eigenvalues strictly
larger than $4C_M/s^2$, (S7) gives
$\|Q_{\rm bad}X_\pm\|_2^2\le T_s^\pm/4$. The complementary
subspace in the range thus has quaternion dimension at least
$3T_s^\pm/4$ by contraction. In particular it supplies a
majority line and an opposite space of dimension at least
$9b/16\ge k/2$. Every unit vector in it has full residual
at most $2\sqrt{C_M}/s$. All matrices and cutoffs used in
extracting these spaces commute with the Kramers structure
on real links as in KC/probes. These are constraints on
ranges of cut vectors, not on their preimages under $D_s$.

Write a chosen unit majority vector as $\varphi=X_+ f$
and any opposite unit vector in the good space as $\psi=X_- g$.
Their preimages have norms at least one by contraction. Since
$\zeta$ is one on both seeds, (S6) gives the two core bounds
of (S2), and also
$$
                 \|f\|\le 2N^{1/20},\qquad
                 \|g\|\le C R^2/\sqrt b .
$$
Evaluate the derivative between these vectors. The two cutoffs
drop out by the derivative path identity. In quaternion notation
the norm after projection to the unit line equals the modulus
of the quaternion inner product. The square root of the
left side of (S2)'s last inequality is thus at most
$$
  \|f\|\|g\|\left(N^{-1/10}+C R^2 e^{-cs}\right)
          \le C R^2 N^{-1/20} \le N^{-1/25}
$$
eventually. Here (S1) applies since $A_+ f$ is in the exact
majority kernel and $A_- g=\mathcal W_{zx}^{1/2}g$. We summed the
truncation errors in square norm over $O(R^4)$ directions
of weights at most one. This proves all the simultaneous
conditions in (S2) on the good scales, completing (S3).

The exponents illustrate two competing costs. Shrinking the
smallest scale worsens the packing loss in (S5), while growth
of the largest scale weakens the residual estimate in (S7).
No lifting from approximate local modes to actual global
kernel vectors is asserted. Neither the converse to (S3) nor
a probability estimate excluding the persistent local tests
is needed for (S4), and neither is proved.

## Coherent comparison on the original small ball

One can dispense with the search over opposite trial spaces,
preserve information about their **common spatial directions**
at different scales and bound a positive part of the true
weak score. The following comparison also gives a variant
of (S3) with the majority trials proportional on nested cores.

Fix a center outside (S5). Choose a single majority-kernel unit
vector $u$ maximizing $\|C_{s_0}u\|$. Its squared core norm is
at least $\tau(B_{s_0})$ by the mean over a kernel basis.
As before $\|C_{2s}u\|^2\le M\|C_su\|^2$ except on at most
$\log(N^{1/10})/\log M$ scales, which is at most $L/20$ by
enlarging the same fixed $M$. Write $\mathcal J$ for the good
scales of this vector and use the previous cutoff $\zeta_s$.
Put $\varphi_s=\zeta_s u/\|\zeta_s u\|$. The commutator proof
of (S7) on this vector gives $\|D_s\varphi_s\|\le C_0/s$
and $\|C_{s_0}\varphi_s\|\ge N^{-1/20}$. For $s<s'$ in
$\mathcal J$ the restrictions to $B_s(z)$ are proportional,
with a common normalization factor across that whole ball.
These vectors also work as the majority lines in the proof of
(S3), after intersecting with the opposite good scales.
Their choice and $\mathcal J$ are independent of $x$.

Use the input space $\mathcal D_s$ of opposite vectors supported
in $B_{2s}(z)$, without restricting the output. Define
$$
 \begin{split}
 T_s &=D_s|_{\mathcal D_s},\qquad
 U_s=\left(a_{z,e}\operatorname{proj}_{\varphi_s\mathbb H}
          (\partial_{ei}D_s)|_{\mathcal D_s}\right)_{e,i},\\
 A_s&=I+s^2 T_s^\dagger T_s+N^{1/10}U_s^\dagger U_s,\qquad
 K_s=C_R A_s^{-1} C_R\big|_{\mathcal H_R},\\
 K&=\left(\frac1{|\mathcal J|}\sum_{s\in\mathcal J}
                                 K_s^{-1}\right)^{-1}.
 \end{split}
$$
Here $U_s$ is stacked into a direct sum, and $\mathcal H_R$
in the compression means just the opposite space on $B_R(z)$.
All inverses are of positive definite matrices on their
indicated domains. These matrices are auxiliary tests with
no determinant or mass inserted into either law. In Loewner
order on the common core one has, for every relevant $x$,
$$
 G_x=C_R \mathcal W_{zx} C_R\big|_{\mathcal H_R}\ \le\ C K .                \tag{S8}
$$

To see this take the full $X=\zeta_s \mathcal W_{zx}^{1/2}$, now without
seed compression. In operator norm
$\|X\|\le1$, $\|T_s X\|\le t+C e^{-cs}+C/s\le C'/s$
by the commutator. The derivative path identity and (S1) give
$$
  \|U_s X\|\le N^{1/20}\left(N^{-1/10}+C R^2 e^{-cs}\right)
                \le C N^{-1/20}
$$
by testing each derivative against the unit quaternion line
of $u$ and using $\|\zeta_su\|^{-1}\le N^{1/20}$. Therefore
$\|A_s^{1/2}X\|^2\le C$, implying $XX^\dagger\le C A_s^{-1}$.
Compression gives $G_x\le C K_s$ because the cutoff is one
on the original ball. To average inverses even for singular
$G_x$, invert $G_x+\epsilon I\le C K_s+\epsilon I$,
average the reversed inequalities, invert again and take
$\epsilon\downarrow0$. This proves (S8) without requiring
the different $K_s$ to commute.

For any $H>0$ take $P=\mathbf1_{[0,H/R^4]}(K)$. On the
exceptional centers use $P=I$ directly. There is an actual
positive splitting of the weak integrand with
$$
 E_m\sum_z\tau(z)\int_0^1
               \operatorname{Tr}_{\mathbb H}(P G_x)\,dx
       \le C H+O(R^4 N^{-1/50}).                                  \tag{S9}
$$
Indeed the rank of the common core is $3|B_R|=O(R^4)$.
Both this trace and the one with $I-P$ are nonnegative and
sum to the whole weak score. On a spatial subset represented
by a core projection $F$ one can instead apply the same
argument to $F G_x F$ and $F K F$ on that subset.
Measurable choices above can be made by projecting coordinate
vectors onto maximizing eigenspaces and taking the first
nonzero projection, then normalizing.

For example a sufficient finite test for the entire local
weak part is bounded marked expectation of
$\operatorname{Tr}_{\mathbb H}K$, with exceptional
centers ignored. One may replace this trace
by its supremum over $\mathcal J$ of size at least $19L/20$
and normalized coherent majority trials obeying the stated
support, core and residual constraints, using zero for an
empty test family. For this version only the links through
$B_{3\max\mathcal S}(z)$ and supplied weights enter the
matrix test. Proportionality can be imposed as dependence
of the two restricted vectors, whose core norms are positive.
This is compact optimization in finite dimensions. Without
a bound on the remaining large eigenvalues, (S9) does not
give the size of the whole mean.
