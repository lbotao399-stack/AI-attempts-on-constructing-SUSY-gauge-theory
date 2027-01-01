# Second order on the whole weak-input space

Use KC = conditioned_kernel_curvature_concentration at
`48d02c84725342207a30d78d77b8f49d644c28cc`, especially its README,
probes (P1)–(P9), transfer (T7) and local (L16).
CF denotes conditioned_first_defect at
`c58ea1dab5f8e20f96645ed08d7d4223796eb34f`.
Use the original first matched node and all the hypotheses of
KC. Work on $Y$ in the fixed protected event $\mathcal A$,
retaining its removals. We keep all the hard determinant, the
exact majority kernel and every accidental zero. No independence
of kernel vectors is used. Put $L=1+\log N$.

Here is a second test on the **remaining** trace in KC (P9).
After eliminating the hard space by a Schur complement, measure
its quadratic coefficient on all the weak inputs. Except on a set
of vanishing probability even after counting all centers, every
real unit combination of the links of a whole radius-$\beta$ ball
has at most **one** appreciable quaternion singular value
in this second test. Its input line may depend on the combination.
We give the scale below. In particular this controls the whole
missed local trace on roots admitting a two-line witness. The
[magnetic construction](patches.md) shows that some large missed
traces have no such witness.

## 1. Matrices at the fixed observation height

As in KC, $M$ is the chirality opposite the protected sign,
$F=D|_M$ for the actual four-AP half-overlap,
$S=\mathbf1_{[0,t^2]}(F^*F)$ on its domain and $P_0^+$ projects
onto the majority kernel. Write $d=6V$ for the complex column
dimension of $F$. The one-Majorana weight after division by
$t^r$ is exactly $w=\prod_{i=1}^d\max(s_i(F),t)$ with **complex**
multiplicities. Thus it costs two powers per quaternion line.
Use the same $S$ throughout the sweep. Write $V_h,U_h$ for the
hard input and output singular frames at heights strictly above
$t$, with diagonal block $H_0=U_h^* F V_h$, and set
$$
 T=V_h H_0^{-1} U_h^* .
$$
Use zero when there are no hard columns. This is the truncated
pseudoinverse. The adjoints of the fixed frames never vary with
the perturbation. Since $D$ is normal, $P_0^+ F=0$.

Use the links $\mathcal L_z$ with tails in
$B_{\lfloor\beta\rfloor}(z)$, and the chosen weights $a_{z,e}$ of
KC (P9). For a.e. sweep coordinate $x$ set $S_x$ and $J_{zx}$
as in that formula. Let $W_{zx}$ project onto the subspace
in $S_x$ with compressed KC Gram eigenvalue strictly below
$N^{-1/5}$. The remainder $S_x-J_{zx}$ is a positive contraction
on this space. In particular on $W_{zx}$ every real aggregate
of first derivatives weighted by $a_{z,e}$, with coefficient
vector of length at most one, has norm at most $N^{-1/10}$
after projection by $P_0^+$. This is a deterministic statement.

A second set of weights $0\le b_{z,e}\le1$ will be specified in §2.
In the main version take velocities
$u_e=a_{z,e} b_{z,e} v_e$ for any real Lie coefficients with
$\sum_{e\in\mathcal L_z}|v_e|^2\le1$, zero elsewhere. In the
unit-weight variant use $u_e=v_e$ on KC's slack links with
$a_{z,e}=1$ and zero elsewhere. Expand along the physical links
$Y_e\exp(su_e)$, using the Lie algebra identification in KC.
$$
 F(s)=F+s F_1(u)+s^2 F_2(u)+\cdots .
$$
The quadratic map on weak inputs and the price used to normalize it are
$$
 B_{zx}(u)=P_0^+\big[F_2(u)-F_1(u) T F_1(u)\big]W_{zx},\qquad
 U_z=1+\|K_z T K_z\|,
 \quad K_z=\exp[-\kappa\,\operatorname{dist}(\cdot,\mathcal L_z)] .   \tag{W1}
$$
Here $F_2$ includes the Taylor factorial. $K_z$ uses distance
to link endpoints as in PI/determinant (D3) and acts on either
side, commuting with chirality. There is no assumption that
$U_z$ is bounded. The subtraction in (W1) is essential.

For $s_2^{\mathbb H}$ the second singular value counting one
per Kramers pair (zero-padded), our conclusion is
$$
 \Pr_m\left\{\sup_{z,x,v}
       \frac{s_2^{\mathbb H}(B_{zx}(u))}{U_z}>
                   C L^C N^{-1/40}\right\}
 \le
 \begin{cases}
 N^{-31/80+o(1)}&h=0,\\
 N^{-211/80+o(1)}&h=1.
 \end{cases}                                                       \tag{W2}
$$
All spectral cuts can be included using the indicated strict
convention. There are only finitely many distinct cuts in each
field. The event can also use a supremum over the admissible
weights, or any measurable selection. We prove a common measurable
exceptional set below. In particular (W2) is a bound under the
actual matched marginal, rather than a calculation at a selected
background.

## 2. A directional estimate for high coefficients

For a fixed mask $J$ of one through eight links use the small
product charts and gauge density $g$ of CF/response (R3),
including the indicator of $\mathcal A$. Shrink the fixed radii
if needed for the complex sign series. In a chart cube $Q$
with point $p$ in its half cube use
$$
 k(p)=\min\left(1,\inf_P
 \frac{\int_Q |P(y)|\min(1,g(y)/g(p))\,dy}
      {\max_{0\le j\le8}\sup_{|v|=1}|\partial_v^j P(p)|}\right).
                                                                    \tag{W3}
$$
Use normalized Lebesgue measure on $Q$, real polynomials of
total degree $\le\lceil L^3\rceil$ with positive denominator,
and zero if $g(p)=0$. Let $k_J$ be the maximum over covering
half cubes. It is measurable by rational approximation and
positive almost surely at fixed cutoff by the polynomial norm
argument of KC (P2). No uniform lower bound is inferred.
Take $b_{z,e}$ satisfying
$$
                \min_{e\in J} b_{z,e}\le k_J
     \quad (\varnothing\ne J\subseteq\mathcal L_z,\ |J|\le8).
                                                                    \tag{W4}
$$
For example use the minimum of the incident certificates at
each link. More favorable choices can be made on a given
collection of links. There are no new cuts on the field.

At a point $p$ choose any complex orthonormal four-frames $A$
in $S$ and $C$ in $P_0^+$. If a space is too small the test
is zero. For a real unit velocity $u$ on $J$ form the scalar
$$
 P_*(s)=\frac{1}{\det H_0}
 \det\begin{pmatrix}
  U_h^* F(s) V_h & U_h^* F(s) A\\
  C^* F(s) V_h   & C^* F(s) A
 \end{pmatrix},\qquad
 \Delta_J=\sup_{A,C,u}|[s^8]P_*(s)| .                             \tag{W5}
$$
Empty hard determinants are one. This is an observable before
the extra weights. The border constant is zero because the
output frame consists of exact zero modes. In particular no
choice of eigenbasis in an isolated soft band is needed.
The observable is measurable by finite-dimensional spectral
calculus and maximization on compact frame spaces. We claim
for $0<\xi\le1$ with $\xi\ge N^{-1}$,
$$
 P_{\mathcal A}\{k_J\Delta_J>\xi\}
          \le L^{O(1)}(t^4/\xi)^{1+1/8}.                          \tag{W6}
$$
The proof works conditional on almost every exterior with
positive mass. The extra $1/8$ in the exponent pays for
counting centers even in even parity.

**Determinant cost.** Use a chart of (W3), with $p$ in its
half cube, and let $j_h$ be the complex number of hard columns.
At a general point $y$ in that chart take the same determinant
before division, using the field there and the fixed frames
from $p$, multiplied by $t^{d-j_h-4}$. Call it $Z_p(y)$.
The number $d-j_h-4$ is nonnegative when the test is present.
On the real cube $|Z_p(y)|\le w(y)$ by products of ordered
singular values. Along the physical ray through $p$ its eighth
coefficient is $w(p)t^{-4}[s^8]P_*(s)$.

As in CF (R4), on the complex polydisk of radius three in chart
coordinates $|Z_p|\le e^{C L^2} w(p)$. Indeed the changed
Wilson stencil on at most sixteen endpoints gives a rank
$O(j)$ difference at degree $j$ in the sign approximation
and operator-norm tail $Ce^{-cj}$. The singular values of
the difference from $F(p)$ are thus bounded by $Ce^{-ci}$.
Factoring by $\max(|F(p)|,t)$ on the right gives the exterior
norm loss $\prod_i(1+Ct^{-1}e^{-ci})\le e^{C L^2}$.
This argument also gives $w(y)/w(p)\le e^{C L^2}$ for all
real $y$ and the reverse bound, by using the maximizing hard
minor based at either point. Frames and the chirality are fixed
in this comparison. The real cube need not lie in the event.

Taylor truncation in the chart at degree $\lceil L^3\rceil$
gives error $e^{-c L^3} w(p)$ on $Q$ through derivatives of
order eight by the polydisk coefficient bound. Take either
a real component or a phase rotation to test the chosen
coefficient. The physical ray in chart coordinates can be
curved. Its derivatives through eight are bounded by fixed
constants since it starts on a half cube and the velocities
are bounded. By the chain rule each eighth coefficient is
bounded by a fixed multiple of the denominator in (W3) on
the Taylor polynomial, plus the approximation error. We may
use finitely many fixed unit directions for each derivative
order with a constant loss, by polarization in dimension
at most 24.

Write $I_Q=\int_Q w g$ and let the test exceed $\xi$ in
this chart, i.e. $k(p)\Delta_J>\xi$. Apply (W3) to the
approximant, using the real bound on $Z_p$ and the lower
bound on $\xi$ to absorb the differentiated error. We get
$$
          w(p)g(p)\le C(t^4/\xi) I_Q.                             \tag{W7}
$$
Indeed the undifferentiated error on the right costs at most
$Ce^{-cL^3}w(p)g(p)$ before absorption. This supplies four
powers of $t$ without assuming any spectral separation.

**Volume cost.** Restrict the responding set in the half cube
to a dyadic bin $W/2<w(p)\le W$. There are $O(L^2)$ bins.
On this set each of the real approximants just used has
supremum $\le2W$, including when its frames came from
some other point of the set. At each responding point at
least one approximant has some directional derivative of
order $1\le j\le8$ of size $\ge c W\xi/t^4$ there. This uses
$k(p)\le1$ and the chain rule above, which uses no order-zero
term for a positive derivative. The directions are from
the fixed finite lists.

For positive bin volume choose a maximal determinant basis
of the whole real polynomial space in its supremum norm
on the responding bin, as in CF §4. Its dimension is
$L^{O(1)}$. Each basis polynomial has modulus at most one
on this set and a test of norm $\le2W$ has all coefficients
of modulus $\le2W$. Thus some basis member has such a
derivative of size $D\ge\xi/(t^4 L^{O(1)})$. For one member,
direction and order, restrict to parallel real lines. On
each line the region $|P|\le1$, $|P^{(j)}|\ge D$ is a union
of $O(1+\deg P)$ intervals and points, by roots of the
four boundary polynomials (ignore identically zero ones).
On an interval of length $l$ the derivative has fixed sign
and a forward difference of order $j$ at step $l/j$ has
absolute value at least $D(l/j)^j$ by repeated integration,
and at most $2^j$ by the value bound. Use interior limits
for open intervals. Hence $l\le C_j D^{-1/j}$. Integrate
over the remaining coordinates and sum over the basis,
directions, orders and bins. Since $D$ can be taken larger
than one for large $N$, the volume is at most
$L^{O(1)}(t^4/\xi)^{1/8}$. With (W7) and the fixed chart
cover this proves (W6). Selection of frames, hard rank or
ray at each point has not introduced a volume factor.

## 3. All local velocities and the actual retained law

Take $\xi=N^{-1/10}$. There are at most $VL^{O(1)}$ masks
in (W4) over all centers. By (W6) and KC (L16), the probability
of any failure $k_J\Delta_J>\xi$ in the actual matched
marginal is at most
$$
            L^{O(1)} V(t^4/\xi)^{9/8}.                            \tag{W8}
$$
Using $t=N^{-r/2+o(1)}$ gives the two exponents in (W2).

For the unit-weight variant use all links with angular slack
$\beta^{-B}$ for fixed $B>0$ as in KC (P7), setting velocities
to zero on the others. Apply (W6) **first** on the full
signed index event $\mathcal A^*$ with its own $k_J$.
On masks of slack links these certificates are at least
$L^{-C_B}$ by the same interior chart argument as KC (P8).
Indeed on the cube of radius $c\beta^{-1-2B}$ there the
relative gauge density is bounded below. Iterated Markov
inequalities up to order eight bound the denominator in
(W3) by a polynomial in $L$ times the supremum on this cube.
A subcube of relative volume at least an inverse polynomial
retains half this supremum. Here dimension is at most 24.
Thus the union estimate for $\Delta_J>\xi$ on slack masks
has only a polynomial loss in $L$. Restricting it back to the
actual $\mathcal A$ costs at most
$Q_{\mathcal A^*}(t)/Q_{\mathcal A}(t)$ and (L16) transfers
to the matched marginal. Use (W8) times that ratio with
constants depending on $B$. In particular (W2) applies when
this ratio is $N^{o(1)}$, including no removals or the PI
removals in KC (T7) with
$Q_{\mathcal A}(t)/Q_{\mathcal I}(t)\ge N^{-51/100}$.
This is not a claim that all links have the stated slack.

At a field outside the exceptional set fix any center, $x$
and frames. The scalar $[s^8]P_*(s)$ for the full ball is a
homogeneous real-variable polynomial of degree eight in the
unweighted velocity coordinates, with complex coefficients.
Each monomial involves a set $J$ of at most eight links.
Its coefficient is bounded by $C\Delta_J$, by restricting
to those links and using equivalence of norms on polynomials
in at most 24 variables. The frames at the common base point
have not changed. With (W4) the velocity factors contribute
at most $k_J$ times the corresponding product of $|v_i|$,
since every link of $J$ occurs. In the unit-weight case
only the already tested slack masks contribute. The number of
coordinates is polynomial in $L$, so in either case
$$
        |[s^8]P_*(s)|\le L^{O(1)}\xi .                             \tag{W9}
$$
This holds simultaneously for all allowed velocities and
frames in the entire ball, with no net of directions.

## 4. Nonzero first derivatives and hard leakage

Now take $A$ in $W_{zx}$ and $C$ in $P_0^+$. Let
$H(s)=U_h^* F(s)V_h$. Write
$$
 D(s)=C^*\big[F(s)-F(s)V_h H(s)^{-1}U_h^* F(s)\big]A .
$$
This is the four by four border after exact elimination of
the hard block, used only near zero where that block is
invertible. Then $P_*(s)=(\det H(s)/\det H_0)\det D(s)$.
Both cross blocks vanish at zero and
$$
 D_0=0,\quad D_1=C^*F_1 A,\quad D_2=C^* B_{zx}(u) A
$$
for the Taylor coefficients. In particular $\|D_1\|\le
N^{-1/10}$ by the weak cut, even with the extra weights.

We obtain the following bounds through order eight.
$$
  \|D_j\|\le C_j U_z^{j-1}\quad(j\ge1),\qquad
  |[s^j](\det H(s)/\det H_0)|\le L^{O(1)} U_z^j .                  \tag{W10}
$$
To check them, write $F(s)-F=K_z L(s)K_z$ with $L(0)=0$
in this paragraph only. On a fixed complex disk
$\|L(s)\|\le C$, $\|L(s)\|_1\le C|\mathcal L_z|$
by PI/determinant (D3) on the ball mask, summing its
exponentially decreasing singular bound. Its proof requires
only the two Wilson gaps and the small complex deformation,
independent of the physical index. It applies to our fixed
chirality restriction by compression. Cauchy gives the same
bounds with fixed order constants on the coefficients.
Expansion of the Schur complement uses the series of
$$
 C^*\left[(F(s)-F)-(F(s)-F)T(F(s)-F)+\cdots\right]A .
$$
Each internal factor $K_z T K_z$ costs at most $U_z$ and
there are at most $j-1$ at order $j$. For the hard determinant
use the rectangular determinant identity to obtain
$\det(I+K_z T K_z L(s))$. Its formal log series through
degree eight has coefficients bounded by
$C_j |\mathcal L_z| U_z^j$, using one trace norm per trace.
Exponentiate through the same degree to get (W10).
The inverse itself need have no uniform analytic radius.

The term using four quadratic columns and hard constant in
$[s^8]P_*$ is $\det D_2$. Every other term uses at least
one first-order column, since otherwise its order exceeds
eight. If the hard order is $a$ and the four positive column
orders are $j_i$, then $a+\sum_i(j_i-1)=4$. Hence (W10)
and the weak bound give
$$
 |[s^8]P_*(s)-\det D_2|
       \le L^{O(1)}N^{-1/10}U_z^4.                                 \tag{W11}
$$
No first-order term has been set to zero. On a real ray
$B_{zx}(u)$ is quaternion-linear. Choose its first two right
and corresponding left singular quaternion lines as the
frames in complex dimensions, unless the second value
already vanishes. Then $|\det D_2|=(s_1^{\mathbb H}s_2^{\mathbb H})^2
\ge(s_2^{\mathbb H})^4$. With (W9), (W11) and $U_z\ge1$
this proves (W2).

### The inverse cost can follow the actual velocity

One may replace $U_z$ in (W2) and §5 by the smaller quantity
$$
 U_z(u)=1+\max_{e,f\in\mathcal L_z}
    \sqrt{|u_e|\,|u_f|}\,\|K_e T K_f\|,                            \tag{W12}
$$
where $K_e$ uses the individual link as in PI. Indeed $K_e/K_z$
and $K_f/K_z$ are contractions. This discounts hard near-resonances
remote from the selected velocities.

For a proof telescope the change of $F$ by successively turning on
the perturbed links. On a sufficiently small common complex disk
one obtains
$$
 F(s)-F=\sum_e |u_e| K_e L_e(s) K_e,
 \qquad L_e(0)=0,\qquad \|L_e(s)\|_1\le C .
$$
Omit zero velocities. For each step, while the previous perturbations
are held fixed, turn on the current **unit** generator with its own
scalar parameter. The sign expansion and changed-stencil proof
of PI (D3) hold between the two complex endpoints on this small
disk. Both have the uniform Wilson series contraction and the
stencil difference is supported only at this one link. Summing
the singular values gives bounded trace norm after the two
individual weights are removed. The weighted difference vanishes
at parameter zero. Schwarz on a smaller disk with parameter
$s|u_e|$ gives the factor $|u_e|$, uniformly in the previous
steps. Cauchy now controls every fixed coefficient of $L_e(s)$.

In a product of perturbations separated by $T$, put
$\sqrt{|u_e|}$ on each leg of its link factor. Each interior
inverse now costs at most $U_z(u)$, including the closing inverse
in a trace of the log determinant. One link factor in that trace
pays its trace norm. The sum over link lists through degree
eight costs only $L^{O(1)}$. This proves (W10) with $U_z(u)$
and polynomial logarithmic factors in both bounds. The weak
first-column estimate is unchanged, so (W11) and (W2) hold
with the smaller normalization and adjusted logarithmic constants.

## 5. What part of the score is controlled

Call a center hit if some weak cut and some allowed velocity
give a second singular value above the threshold in (W2).
The entire remaining trace of KC (P9) on hit centers has
expected AC norm at most
$$
 C\beta^4
 \begin{cases}
 N^{-31/80+o(1)}&h=0,\\
 N^{-211/80+o(1)}&h=1 .
 \end{cases}
$$
Indeed the derivatives on any chosen subregion are nonnegative,
the spatial projection has rank $O(\beta^4)$, and the genuine
majority-kernel origin weights $\tau_Y$ sum to one. This includes
origins of high curvature. The comparison with the whole minimal
cross term on these spatial sets is available by SD/root (R4),
without transferring a test through the posterior.

Alternatively choose **one** velocity measurably for each
$Y,z,x$, allowing dependence on the cut. Write $P=S_x-J_{zx}$
and on $W_{zx}$ use
$$
 Z=\min(I,N^{1/25}B_{zx}(u)^*B_{zx}(u)/U_z^2)
$$
extended by zero elsewhere. Split the weak derivative using
$P^{1/2}ZP^{1/2}$ and $P^{1/2}(I-Z)P^{1/2}$, retaining the same
spatial half-trace and origin weights as KC. Their sum is exact
and each derivative is positive. For the first part the expected
AC norm of the primitive vanishing at zero is at most
$$
                        1+N^{-1/100+o(1)} .
$$
Off the hit event the leading quaternion line costs at most
one. The remaining norm of $Z$ is at most
$L^{O(1)}N^{1/25-1/20}$ by (W2), paid against the spatial rank.
On the exceptional event use the spatial rank alone.
The same estimate applies to convex mixtures of these tests.

A sufficient extra input for a bounded local contribution is
that the remaining integral after this split be bounded. One might try to prove coverage by requiring that whenever
$$
 \tfrac12\operatorname{Tr}(C_z(S_x-J_{zx}))>C
$$
for the spatial projection $C_z$, there exist two orthonormal
weak quaternion inputs and a velocity such that the normalized
quadratic map on their span has least singular value
$\ge N^{-1/50}$. This would make all above-threshold instances
negligible by (W2). [Patches](patches.md) disproves this implication
on the full ball. Integrated coverage remains open. The different velocities need not see
the same leading line. The normalization may be large and
the projected quadratic responses may vanish. The result does
not bound the remaining joint mean or any long-distance term.
