# The full forty-dimensional space of measured equations at weight nine halves

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E10.2, E08.2 and E12.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input **4394594abbd9f0a0e4780bd867843692ab398776**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7, pp. 954–955, for the
shared substitutions. Assume the estimates of §§7–16 and
118–120 used in the cited adjoint inputs. Use the selected
massless four-axis antiperiodic SU(2) adjoint Majorana
half-overlap, periodic fundamental links, angle zero,
trivial imposed center, original vacuum and all saturations.
Take the cutoff limit at fixed selected period first.

* [Spin rank (1)–(8)](overlap_spin_rank_dec27.md)
  **8a3db1e2973ee21afa068252b6079a4616edc9dc**.
* [Rank (1)–(8)](overlap_gluino_rank_dec27.md)
  **76b427dfbee7982027d47cee8a6b7d04c1da9512**.
* [Window (1)–(6)](overlap_gluino_window_dec27.md)
  **143292b31c0dcf22f2c15ca0c69f3e392a8d90aa**.
* [Moments (1)–(10)](overlap_gluino_moments_dec27.md)
  **ca5ca3d599f92fbbe5b6d59509c4f6e8c83b3940**.
* [Short (1)–(31), especially Lemma 3(d)](overlap_schedule_short_distance_dec26.md)
  **405ee400d23b32b4ea4bdf69bd671c8a1e94a5e2**.
* [Equations (1)–(18) and Table 1](overlap_schedule_field_equations_dec26.md)
  **674823e519b703f01a1f50f78ac91f3258a65b38**.
* [Symmetry (6), Theorem 3 and Proposition 1](overlap_schedule_symmetry_dec26.md)
  **3d37f7dc1b91786a7556e9a66f32785911267f97**.
* [Columns (1)–(10)](overlap_schedule_columns_dec26.md)
  **0af3494e8e99bbc22130965f8848da43fbe0af50**.
* [Fields (1)–(5) and Lemma 2](overlap_fields_all_dimensions_dec25.md)
  **62a24320746e84e9a011578754baed6f9886bbbd**.
* [Products (3)–(12)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Null (13)–(22)](overlap_schedule_null_operators_dec26.md)
  **bd745e458279910f444eaa5ad59139a968b680b9**.
* [Birth §§1–2](overlap_division_birth_dec25.md)
  **170603305e81144c98941902622042c53fb9ad61**.
* [Hybrid (2)](overlap_original_current_hybrid_dec27.md)
  **447ccfffabbbf4103f96167ce1f398de064e2c30**.
* [Phase (1)–(2)](overlap_current_phase_dec25.md)
  **74ff4c73469dbef9ecc1b11e5e54a8da1c763000**.
* [Reflection (12)–(14), §5](overlap_schedule_reflection_dec26.md)
  **beb174559c379ad9e4ffc9b8e89671e49aeee1ba**.
* [Charges (1)–(3)](overlap_physical_charges_dec25.md)
  **3748d6370edb846beba2f360eb611057151418b2**.
* [Incidence (1)–(4)](overlap_variation_incidence_dec27.md)
  **02ede945f88b2757c5fedf9d1f0454448adda994**.
* [Separated (1)–(3)](overlap_physical_current_deletions_dec26.md)
  **edab90a8a9682744de1942fb76ac6a3278f9a0cc**.
* [Current (1)–(5)](overlap_marginal_current_dec27.md)
  **ded8854379930864d38f6ac3f2b21acf75ce1a54**.
* [Projection (1)–(7)](overlap_curvature_projection_dec27.md)
  **dc0b08dd826d19f136e698d31c973742f24b7e44**.

Use the zero vacuum energy selection of Symmetry, Proposition 1,
and the full centered coefficient outputs of Incidence. Work over
the complex numbers. The domain here is the entire odd null space
$\mathcal N_{9/2}$ in Equations (15). We do **not** impose a
spinor intertwiner or fix the output chirality.

**Result.** On singletons with unrestricted fixed-level measurements,
the null space of dimension $136$ has measured rank $40$. Its
measurement kernel is the limiting $96$-plane of the summations by
parts. There is a distinguished $24$-dimensional subspace of this
quotient represented by the **pure gluino** rows, obtained with an
exact subtraction of all gauge rows before the limits. The remaining
quotient has dimension $16$. We give the normalizations as convergent
**relative** coordinate maps. The conclusions hold first at all
sufficiently large fixed selected periods and then in the period
limit. Section 5 specifies the limitations of this assertion.

## 1. Free rows and the detecting tests

Use the increasing pairs $\pi$ to index the six plane components.
Two families of free equations in field order are
$$
 \begin{aligned}
 L(l)&=\sum_{\pi,\alpha}l_{\pi\alpha}
         F_\pi\cdot(\gamma_\mu\partial_\mu X)_\alpha ,\\
 R(r)&=\sum_{\nu,a}r_{\nu a}
          (\partial_\mu F_{\mu\nu})\cdot X_a .
 \end{aligned}                                                     \tag{1}
$$
Use the ordinary profile. There are no other free equations besides
these and summations by parts at this total weight. Indeed an
adjoint multiplier of weight two for the Dirac equation is a
curvature and one of weight $3/2$ for the gauge equation is a letter.
There is no smaller allowed multiplier or derivative of an equation
by Equations, Lemma 1. There are $24\cdot4$ summations by parts,
independent on their profile entries. The $40$ equations in (1)
are independent on their ordinary entries by Table 1. In particular
the null dimensions are $96+40=136$ and the quotient by the entire
null space has dimension $24+156=180$. Use this basis for the
finite rows of Equations (2), (4), (5), with their full internal
terms and their stated slot units.

Use $q,s,t,M,P_q,\varepsilon_q,K$ and the profile convention
of Window §§1–2. Fix two distinct points $y_0,z_0$ in profile
coordinates. Take nonnegative unit-mass $p,b$ supported in small
balls around them. Use a spin profile component $f$ supported at
positive distance from the second ball. The choice on the first
ball will be specified below. At the retained level $s$ let
$$
 \begin{aligned}
 A_{ij}&= M^{-1}\sum_y p^{(q)}(a_s y)\,[X_i\cdot X_j](y),
                   && i<j,\\
 B_\pi&=\sum_y p^{(q)}(a_s y)\,[F_\pi\cdot F_\pi](y),\\
 T_{\sigma k}&= M^{-1/2}\sum_z b^{(q)}(a_s z)\,[F_\sigma\cdot X_k](z).
 \end{aligned}                                                     \tag{2}
$$
Here $F$ in a measurement is the clover times $\sqrt{\beta_q}$
as in Window (3), and the common masks and the ordering are
those of Window and Spin rank (1). Use all pairs of the near
label $A$ or $B$ with the far label $T$. For $D=A,B$, use
$Y_D=(D-\omega(D))T$ with the same indicated order and the
limiting number at this fixed $q$. The letters are centered
throughout. The fixed limiting coefficients in the tests can
be used by linearity on the finite raw basis, as in Window §1.
The one-label subtraction for $D$ never multiplies a variable
normalization in the regulator limits.

For a coordinate $V$ in the full odd source space, set
$$
 H_{D,q}(V)=\omega\big(O(I_q V; f^{(q)})Y_D\big),
                                                               \tag{3}
$$
where $I_q=a_r^{-4}\mathcal L_{q,r}^{-1}E_q$ as in Window.
Here $r$ in a level subscript denotes the reference level.
These are the connected three-label values by parity.
They have limits for each fixed $q$ on the shared measurements.
We will use the following comparison.

* On the full space $|H_{D,q}(V)|\le P_q^C M^C|V|$.
* On (1), $H_{D,q}$ tends to the connected free Wick value of
  the same three polynomials on $f,p,b$ with both field-strength
  lines obtained by differentiating the free potential covariance
  as a distribution. The error on a fixed unit ball tends to
  zero with the bound of Spin rank (6), with possibly larger $C$.

## 2. The collision with a measured field strength

Here is the distributional detail needed for $R(r)$.
For the near line between one oriented unit curl and one measured
clover let $k_s(n)$ denote its covariance on the cover, with
integer displacement $n$. Use the color and normalization of
Short (5), with the clover average at its indicated corner.
For the rescaled kernel $K_M(n/M)=M^4 k_s(n)$ and compact
smooth $\phi$ in a fixed ball we claim
$$
 \left|M^{-4}\sum_n K_M(n/M)\phi(n/M)
                 -\langle K,\phi\rangle\right|
       \le P_q^C M^{-1}\|\phi\|_{C^8}.                              \tag{4}
$$
$K$ is the free two-curl covariance **including** its contact at
zero. The same estimate holds after translating the singularity
to any other grid site in a fixed compact set.

In fact with $\widehat\phi(p)=\int e^{-\mathrm i p x}\phi(x)dx$
the first pairing is
$$
    (2\pi)^{-4}\int_{\mathbb R^4}
            \widehat k_s(-p/M)\widehat\phi(p)\,dp ,
$$
using the periodic symbol on all of $\mathbb R^4$. This follows
by integrating over the momentum cube and summing the shifts of
$\widehat\phi$ by $2\pi M$ times lattice vectors. The shifted
series converges absolutely and gives the sampled test by
Fourier series. By the symbol proof of Short, Lemma 3(d),
$\widehat k_s$ differs from the homogeneous Maxwell symbol
by at most $P_q^C |p|$ at momentum $p$ near zero. The clover
multiplier has value one and first derivative bounded at zero,
so obeys the same estimate. More explicitly the linear terms
of both differences in (5) of Short are exterior multiplication
by $\mathrm i p$ and its adjoint. Since $H_s(0)=1$, the
leading inverse on the link space is the scalar inverse of
$|p|^2$, with the fixed color convention. The two exterior
factors kill the longitudinal part. Thus the degree-zero
symbol is exactly the two derivatives of Charges (1), with
no undetermined constant matrix in momentum space.
On the rest of the cube the same difference estimate follows
by the absolute symbol bound and the strip and inverse bounds
there, enlarging $P_q^C$ to pay for the comparison radius.
Equivalently expand the analytic $H_s$ on a ball of radius
$P_q^{-C}$ by Cauchy's bound and use the global bound elsewhere.
The periodic extension and the bounded homogeneous symbol still
give a bound $P_q^C|p|/M$ on their difference at $-p/M$.
Integrating against $(1+|p|)^{-8}$ proves (4). A value assigned
at the single zero frequency is immaterial. This step uses the
symbol and would not follow just from agreement away from the
diagonal.

**Reduction to the flat value.** For $B,T$ the starts are
exactly the types of Window (3), allowing any single square
and plane. All $H_{D,q}$ use the centered even reading, so
the partition consisting of the square alone and the two
odd labels is removed even if the square has nonzero mean.
For $A,T$ use the raw pair of Spin rank (1) in place of
the square. At $s$ its total cost is bounded by $P_q^C M^3$.
The other new label costs at most $P_q^C M^{7/2}$.
In both cases the full source space at the old label has
the single-label bound of Short, Lemmas 1 and 4, through
$9/2$. Thus Window (6) and the cell estimate there apply
to every subset. The counting uses at most three labels
per cell, with the old label alone above $s$, then the new
raw ends on the first joint step. The common guard is
carried on the same assigned domain in Hybrid (2).
This gives the first comparison bound and the reduction
to the total three-label scalar as in Window §3. The local
constants in the comparison may depend on the fixed profiles.

For (1) every old term has one curl and one regular letter
on the flat comparison, with one derivative. Its endpoints
cannot pair with each other. In the $A,T$ triangle the line
from the old root to $A$ is a mixed spin pair, that from
the root to $T$ a curl pair and that from $A$ to $T$ a
raw spin pair. In the $B,T$ triangle the line from the
old root to $B$ is a curl pair, that to $T$ a mixed spin
pair and that from $B$ to $T$ a curl pair. Keep both
assignments at the repeated near type. The raw and mixed
pairs in the same word follow by the minor expansion of
Spin rank §2, with the signs for the ordered factors
$O,D,T$. Keep the orientation of every edge when moving
its source. In particular there is the phase of the two
odd labels in Phase §1. The old test and $T$ have one spin
each and $A$ is an ordered even pair with its field
conversion. A contraction within $D$ is disconnected and
is removed before taking the comparison.

These are all the changes to the starts in Window §§4–5.
In particular the difference between the arriving old
label and the one started regularly at $t$ uses the
differenced bound at $s$, before any join. The errors
from the masks and from replacing the kernels use the
same finite minor expansion as in Spin rank §2.
There are at most three lines and the extra absolute
cost of the raw starts is bounded by fixed powers of
$M,P_q$. The sums of the errors in the steps from $t$
through $q-K$, and the change below $q-K$, obey the
second term of Spin rank (6). The analytic projections
and any equal-site parts of the spin pair are treated
as in Moments §2. Only the flat connected graphs just
listed remain.

**First moments.** With measure $M^{-4}$ per grid variable
the outside factor in $A,T$ is
$M^{12} M^{-3-4-3}M^{1/2-1-1/2}=M$.
For $B,T$ it is $M^{12} M^{-4-3-4}M^{1/2-1/2}=M$.
Use the open coefficients of Moments (3), with $\xi$
the corner offset of the curl, $\eta$ the spin offset and
$\delta$ the descendant test displacement. Its proof
uses the slot types, the degree and the first polynomial
readings. It holds for every component of (1). In particular
use Moments (4) to remove any alternating triple on the
first curl moment. This leaves the indicated derivative
in $R$ on arbitrary smooth arrays, since the difference
vanishes on closed affine forms. The forward Bianchi
combination used in this correction is identically zero
when paired with the actual curl, also against the other
slots. For $L$ the surviving moment is the indicated spin
derivative. Constant and first profile moments vanish on
both rows.

Shift the physical root to keep the near line fixed.
For $A$ the first-order terms, besides the near line and
the two other tests and their connecting line, are
$$
        ((\delta-\eta)\cdot\partial f)K_{\rm far}
                  + f\,(\xi-\eta)\cdot\partial K_{\rm far}.
$$
For $B$ they are
$$
        ((\delta-\xi)\cdot\partial f)U_{\rm far}
                  + f\,(\eta-\xi)\cdot\partial U_{\rm far}
$$
with $U_{\rm far}$ the free spin line. Keep the *actual*
far kernel in the constant term up to cancellation.
The displaced tests have fixed compact support in the
slightly enlarged ball away from the far label for every
retained offset. The bounds of Moments (7)–(9) on the
Taylor remainder, telescoping along integer shifts and
taking the derivatives on the descendant test, therefore
cost at most $P_q^C(1+\log M)/M$ after summation. In
the first case the near spin line has the weak comparison
of Moments §2. In the second, use (4) on the smooth
first-order factors, with the singularity translated to
zero. All needed derivatives are uniformly bounded by
fixed profile norms and the separated free kernels.
The remaining grid errors use ordinary first derivatives
in the two other variables after this translation,
by the same test estimate on their derivatives.
The terms with negative displacement of the near slot
are distributional integration by parts in the physical
root. Those with positive displacement of the far slot
differentiate that kernel directly. This proves the
second comparison, including the case of an actual
derivative on the near curvature.

## 3. Choosing forty tests

Set $Z_{\pi i}=F_\pi\cdot X_i$ in free field order.
The matrix between $Z(y_0)$ and $Z(z_0)$ is nonsingular
by Short, Theorem 3. First take $f=1$ on the near ball.
In $H_{A,q}$ only $L$ has a nonzero free response.
The Maxwell equation on the line to $T$ is zero away
from the far support. In the $L$ response the left
Dirac derivative is $-2\mathsf C^{-1}\delta_0$.
Putting
$u_{\pi i}=-2\sum_\alpha l_{\pi\alpha}(\mathsf C^{-1})_{\alpha i}$,
the near label therefore becomes
$$
              \sum_\pi(u_{\pi i} Z_{\pi j}-u_{\pi j} Z_{\pi i}).
                                                               \tag{5}
$$
Indeed the contraction with $i$ precedes that with $j$
in the order of (3). Pair with every far $Z_{\sigma k}$.
For each $i$ use a $j\ne i$. The coefficients of $Z_{\pi j}$
recover that column of $u$ once the nonsingular two-point
matrix has been removed. This gives rank $24$.

For $H_{B,q}$ the spin derivative of $L$ has no near
spin label to hit. For $R$ put $W_\nu=\sum_a r_{\nu a}X_a$
and take $\pi=(i,j)$, $i<j$. The leading free response is
the pairing with $T$ of
$$
       -2c\,F_{ij}\cdot
        \big(\partial_i(f W_j)-\partial_j(f W_i)\big)
              \quad\hbox{on }p,\qquad c=4\pi^2\kappa'>0 .          \tag{6}
$$
In fact the potential covariance satisfies
$\Delta(\kappa'/|x|^2)=-c\delta_0$.
Taking the divergence on the first curl cancels the
longitudinal term against the second curl. For the
$F_{ij}(y)$ end the remaining kernel is
$-c(\delta_{\nu j}\partial_{y_i}-
     \delta_{\nu i}\partial_{y_j})\delta(x-y)$.
The derivative acts on $f$ and the far spin line at $x=y$.
The two choices of near curl yield the factor two.
This is why (4) matters even in a connected expectation.

Now use profiles with $f(y_0)=0$ and with one prescribed
coordinate derivative equal to one there, all others zero.
For each $\nu$ take one other direction $\mu$ and the
oriented plane with entries $\mu,\nu$. As the balls shrink
smoothly to $y_0,z_0$, (6) on the derivative in direction
$\mu$ reduces, up to the displayed nonzero factor and
orientation, to $F_{\mu\nu}\cdot W_\nu$. The term with
a derivative on the spin line vanishes in this limit by
separation. Pairing with every $Z_{\sigma k}$ thus detects
each of the four rows of $r$. This gives rank $16$.

The shrinking argument concerns only smooth **free**
off-diagonal kernels after doing the distributional
calculation. Choose sufficiently small fixed balls and
fix $24$ and $16$ tests with invertible minors. Use the
same profiles for all $q$. In the free limit the matrix
on (1) is block diagonal with both chosen minors invertible.

## 4. Relative coefficients and the kernel

Choose $180$ separated dual tests for a complement of the
free null space. The construction of Spin rank §4 gives
a linear correction $V\mapsto V^{[q]}$ on the free null
space with $|V^{[q]}-V|\le C\varepsilon_q|V|$ and
$I_q V^{[q]}\in\mathcal N_{9/2}$. To recall the dimension
argument, the separated readings are within $C\varepsilon_q$
of the free ones in norm on the whole source space by Short
(9). The restriction to the chosen complement has bounded
inverse. Subtract that inverse on the readings to land in
the kernel. The physical preimage lies in that kernel
and already has the full kernel dimension $136$ by
Equations (15). The profile entries use derivatives in
the rescaled units of Short. The first comparison after
(3) shows that this correction costs
$P_q^C M^C\varepsilon_q=o(1)$ in our forty tests.
Consequently the full matrix of these tests is invertible
on the forty corrected vectors for one **fixed** large $q$.
The $B$ minor alone is invertible on the sixteen corrected
$R$ vectors. From now on fix this $q$, writing $U$ for
the list of the $24$ physical vectors from $L$ and $W$ for
the $16$ from $R$. Use columns for both lists.

Let $a_N(V)\in\mathbb C^{24},b_N(V)\in\mathbb C^{16}$ be
the **actual** two coefficient columns of $R^{V_N}$ in
Equations (13), on the finite rows chosen in §1, including
$a_r^4$. Suppress the period $d$ in the notation.
Thus the primary of Incidence is
$\mathcal I_N(\mathcal R_1 a_N(V)+\mathcal R_2 b_N(V),T;Y)$,
writing the two lists of raw equations as row vectors.
No charge projection of an isolated term is used.
Let $m_N(V)$ be the forty tests of the primary on the
empty physical list, $m_{B,N}$ the last sixteen tests.
These converge in the two limits by Incidence (3)–(4).
At every fixed test (3) the limiting value on a physical
null vector is the singleton value because the row is odd.

On the $B$ tests alone one has
$$
      m_{B,N}(V)=D_N b_N(V)+O_{q,d}(a_N^P)|V|
                         \qquad(\text{every fixed }P>0),           \tag{7}
$$
where $D_N$ is the $16$ by $16$ matrix of the **whole**
gauge rows on these tests. Indeed only $T$ contains an
exterior letter. Every contributing path to that slot
is separated from $f$ by a fixed positive margin at
the chosen $q$. As in Rank §2 the identity part of the
one deletion in $\mathcal R_1$ misses it, and the
overlap part costs a power times an exponential in
$-1/a_N$ by Separated (3). This works for each plane
and spin separately. The bound of Equations (13)
on $a_N$ pays only another power. In particular this
estimate has never differentiated an auxiliary draw.
All such derivatives in $\mathcal R_2$ remain inside $D_N$.

The product $D_N b_N(W)$ converges with invertible
successive limits. Hence each factor is invertible
beyond the successive thresholds, and
$$
  \lambda_N(V)= b_N(W)^{-1} b_N(V)
         \ \longrightarrow\ \lambda(V)=m_B(W)^{-1}m_B(V)          \tag{8}
$$
in the successive sense. Here $m$ denotes the final
limit. Multiply both arguments by $D_N$ **before**
taking limits. In particular no estimate on $D_N^{-1}$
alone has been used. This also proves the periodwise
statement in linear map norm, by using a fixed basis.

Set
$$
 \begin{aligned}
   c_N(V)&=a_N(V)-a_N(W)\lambda_N(V),\\
   m'_N(V)&=m_N(V)-m_N(W)\lambda_N(V).
 \end{aligned}                                                     \tag{9}
$$
These are exact subtractions. On *any* test at this
cutoff the resulting primary has coefficient $c_N(V)$
on the pure gluino rows and zero on all gauge rows.
The first $24$ readings $m'_{A,N}(U)$ converge with
invertible limits, by the Schur complement of the
full test matrix. They factor exactly through $c_N(U)$.
Consequently that coefficient matrix is invertible and
$$
      \mu_N(V)=c_N(U)^{-1}c_N(V)
         \ \longrightarrow\ \mu(V)=m'_A(U)^{-1}m'_A(V).            \tag{10}
$$
This follows by using the same left factor of raw
readings in numerator and denominator. Again both norm
limits exist.

In particular on any allowed measured singleton the
values on $W$ and on $U-W\lambda_N(U)$ with coordinates
$\lambda_N(V),\mu_N(V)$ give the exact finite primary.
Taking the limits gives the upper bound $40$, and the
chosen readings give equality. The $24$-dimensional
pure subspace modulo the kernel has precisely
$\lambda=0$. More intrinsically it is the part invisible
to all the tests with exterior letters at positive
distance from the variation, even when the *gauge*
measurement touches it. For the inclusion use the
argument of (7) on the subtracted primary, whose
coefficients are bounded by $C_{d,\epsilon}M_{0,N}^{1/2+\epsilon}$
by (8) and Equations (13). For the converse the chosen
$B$ tests suffice. This statement uses fixed local
tests and the collar and displacement margins of
Reflection §5.

Finally at finite cutoff the common kernel of the
coordinate maps (8), (10) is precisely $a_N=b_N=0$.
The projection onto it is
$$
     1-W\lambda_N-\big(U-W\lambda_N(U)\big)\mu_N.
$$
Indeed $\lambda_N(W)=1$, $\mu_N(W)=0$,
$\mu_N(U)=1$. It converges in the two limits by
(8)–(10). Transporting by the finite null projection
which tends to the inclusion gives the limiting
$96$-plane of the effective summations by parts.
The two coordinate maps are independent of the
successful measuring minors once the two lists of
physical vectors and the finite prescription are fixed.

## 5. Scope for products

For any fixed list with no secondary incidence the same
finite identities give two separately convergent
families on arbitrary measurements. Use the primaries
on $W$ and the **pure** primaries on $U-W\lambda_N(U)$.
This includes any number of dimension-three fields
at arbitrary coincidence by Incidence §3. On a general
list the identical subtraction with the **completed**
operations converges. Additional terms in that case
do not disappear from the primary by the rank assertion.
The gauge readings (7) are insensitive to a gluino row.
They do not select a lift of the sixteen-dimensional
quotient to a pure gauge operation on *every* test.
In particular (8)–(10) do not determine the ratio to
$Z_N$ left open in Rank §4. No grade is assigned.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
