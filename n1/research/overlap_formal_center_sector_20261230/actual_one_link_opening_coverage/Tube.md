# An integrated obstruction and a four-angle repair

Use [README](README.md) for notation and scope. We work on the
genuine untwisted law $B=0$ with all based gauge variables. Global conjugation may move a field outside the chart.
Q/consequence.md lines 138–171 used seven nontrivial fluxes, a
single exact quartet and positivity of the *second* deletion in
small neighborhoods. At that center the first deletion vanishes.
Here there are two resonant quartets, also with vanishing first
deletion at the center. We compute the actual nearby first-deletion
integral and a different set of successful moves.

## 1. Hard products stable in a link ball

Use the flat $F_\theta$ in [Flat](Flat.md),
$|\theta|_\infty\le\tau\le1/16$, in constant-link or wrap gauge.
Write $F=F_\theta$ for short. For $U$ within radius $R$ of $F$
in the Euclidean norm of the fundamental link chords,
uniformly for sufficiently small $R$ and large $N$,
$$
 \begin{aligned}
 |\sigma_i(U)-s_F|&\le C R/N^2,\qquad i=1,\ldots,4,\\
 \sigma_5(U)&\ge c/N,\qquad
 \left|\log\frac{H_4(U)}{H_4(F)}\right|\le C(R^2+R/N).             \tag{T1}
 \end{aligned}
$$
Here $s_F$ is the common soft height in (F2), including zero.
Take $R$ small enough to stay in the strict collar by the four-link
telescoping bound. Work in uniform gauge, transporting the perturbation
by the same gauge transformation.

Let $P$ be the eight-dimensional flat soft projection and $Q=1-P$,
$T=D(F)^{-1}Q$ with only the hard part inverted, $\Delta=D(U)-D(F)$.
By [Local](Local.md) §2, $\|T\|_{2\to\infty}\le C$,
$\|T\|\le N$, $\|\Delta P\|\le C R/N^2$, and
$\|\Delta z\|_2\le C R\|z\|_\infty$. Moreover
$$
                         \|\Delta T\|_{\rm HS}\le CR .             \tag{T2}
$$
Each site row of $T$ has bounded Hilbert–Schmidt norm because there
are twelve output slots at the site. In the sign resolvent (L2),
the right resolvent multiplies this bound by $C f(t)$ by its
summable rows, the Wilson difference costs $CR$ in the resulting
full Hilbert–Schmidt norm by finite incidence, and the other
resolvent costs $f(t)$. Integrate $f(t)^2$.

On $Q$ we have $\|D(U)z\|\ge(1-CR)\|D(F)z\|$, proving the
fifth-height estimate. The soft trial space gives the upper half
of the first estimate. For a unit eigenstate $z$ in this soft group
(L6) gives $\|z\|_\infty\le C/N^2$. Subtract
$\|\Delta z\|\le CR/N^2$ from $\|D(F)z\|\ge s_F$ for the lower
half. Also $\|Qz\|\le C R/N$ by the shifted hard inverse in
operator norm, since $|\zeta|\le1/(2N)$ for the soft eigenvalue.
Thus $\|P'-P\|_{\rm HS}\le CR/N$ for the soft projection $P'$
of $U$, using an orthonormal soft eigenbasis and the trace identity
for two projections of equal rank.

### 1.1. The trace term

Let $B=Q D(U)Q$ acting on $Q$ in this paragraph, and $B_0=Q D(F)Q$.
The operator $BB_0^{-1}=I+X$, $X=Q\Delta T|_Q$, has
$\|X\|_{\rm HS}\le CR$. Thus
$$
 \log|\det B/\det B_0|=\operatorname{Re}\operatorname{Tr}X+O(R^2).
$$
All terms from order two onwards are bounded in modulus by
$\|X\|_{\rm HS}^2\sum_{k\ge2}\|X\|^{k-2}/k$. For the linear
term a Hilbert–Schmidt bound alone loses $\sqrt V$.

Write each link as $F_e\exp A_e$ with
$\sum_e\|A_e\|^2\le C R^2$. Replace $\Delta$ by its first variation
$\dot D$ at $F$ at cost $O(R^2)$ in $\operatorname{Tr}(\Delta T)$.
The Wilson difference has bounded incidence per row and column,
with row and column absolute sums of $\ell^2$ size $O(R)$. Its
remainder after linearization has total absolute sum $O(R^2)$,
by the adjoint representation in fixed dimension. In the resolvent
expansion this linearization remainder between two flat resolvents
has total absolute sum $O(R^2 f(t)^2)$. The quadratic resolvent
remainder with two full Wilson differences costs $O(R^2 f(t)^3)$
in the same sum. For the middle resolvent use its entrywise absolute
matrix from $\ell^2$ to $\ell^2$, bounded by $C f(t)$ by its
uniform row and column sums, against the two $\ell^2$ lists of
column and row sums. The outside resolvents cost $C f(t)$ each.
Both errors are integrable in $t$. Each entry of $T$ is bounded
by its $2\to\infty$ norm, proving the claimed trace remainder.

For $\operatorname{Re}\operatorname{Tr}(\dot D T)$, translations
with compensating site spin signs force equal coefficients at every
link in one direction. Constant rotations around axis three kill
the two transverse Lie components. Both symmetries preserve the flat
field and transport the spectral projections. With $A_e=-i\sigma_3/2$
on every link of direction $\mu$ and zero elsewhere the functional is
$2N\partial_{\theta_\mu}\log H_4(F_\theta)$ since this perturbation
increments $\theta_\mu$ by $N$ times the path parameter.
The flat hard subspace in the uniform gauge is fixed on this chart.
By (F4) the log derivative is bounded. Each link coefficient is
at most $CN/V$, so Cauchy–Schwarz gives
$|\operatorname{Re}\operatorname{Tr}(\dot D T)|\le C R/N$.

### 1.2. Passing to the true hard product

Put $Q'=1-P'$ and let $A:Q\to Q'$ and $E:Q\to P'$ be the maps
obtained by orthogonal projection. Then
$$
 B=A^\dagger D_{\rm hard}(U) A+E^\dagger D_{\rm soft}(U) E,
 \quad A^\dagger A=I-E^\dagger E,\quad
 \|E\|_{\rm HS}\le CR/N.
$$
There are no off-diagonal blocks in this splitting by normality.
The first term is invertible with inverse norm $O(N)$ and its
log absolute determinant differs from $2\log H_4(U)$ by
$\log\det(I-E^\dagger E)=O(R^2/N^2)$. The second term has trace
norm at most $C R^2/N^3$, so its relative contribution to the
log absolute determinant is $O(R^2/N^2)$ by the same series.
Finally $|\det B_0|=H_4(F)^2$. This proves (T1), including cases
where the full Pfaffian vanishes. In particular
$$
 H_4(U)\asymp N^4 p_{\rm AP}                                       \tag{T3}
$$
by (F4). Dropping this hard product would change the comparison by
an extensive free energy.

## 2. A full-dimensional chart of the original Haar law

Fix a spanning tree using only nonwrap bonds, a root and one
distinguished outgoing wrap bond in each of the four directions.
Set tree links to identity using based site gauges. The $V-1$
gauge coordinates are unrestricted and the $M=3V+1$ remaining
chords have independent probability Haar **before** multiplication
by the density. Indeed condition on the tree links and apply left
and right multiplication to each remaining link. Transform the
tree links to site gauges one leaf at a time by Haar invariance.
This gives a global measurable bijection with product Haar and
continuous inverse. All gauge-invariant quantities below are
independent of those $V-1$ coordinates.

Write $L(t)=\exp(-it\sigma_3/2)$. At each distinguished wrap use
$$
 L(\pi+\theta_\mu)
 \begin{pmatrix}\sqrt{1-|z_\mu|^2}&z_\mu\\
       -\bar z_\mu&\sqrt{1-|z_\mu|^2}\end{pmatrix}.
$$
For every other wrap bond in direction $\mu$ take
$L(\pi+\theta_\mu)\exp(-i X_e\cdot\sigma)$, and for every nonwrap
chord take $\exp(-i X_e\cdot\sigma)$. Use the box
$|\theta|_\infty<\tau$ and the real Euclidean ball
$$
 |y|^2=\sum_\mu |z_\mu|^2+\sum_e |X_e|^2<R^2,\qquad
                       m=\dim y=3M-4=9V-1 .
$$
Call the resulting open set $\Omega_R$. Each coordinate is recovered
uniquely, first from the phase of each distinguished upper left
entry and then by the small logarithm. In these gauges the angle-only
field is exactly flat and the chord radius is at most $2R$.
Take $R$ small enough in (T1) and below. No admissible fields are
removed from the law. We compute a restricted contribution.

In these coordinates, suppressing the probability gauge variables,
$$
 dU=C_V\,J(y)\,d^4\theta\,d^m y,\quad
 C_V=(4\pi^2)^{-4}(2\pi^2)^{-(M-4)},\quad
 J(y)=\prod_e\left(\frac{\sin |X_e|}{|X_e|}\right)^2 .             \tag{T4}
$$
Haar on the unit three-sphere has uniform second complex coordinate
on the unit disk and independent uniform phase of the first
coordinate. Rotating the second by that phase preserves its
area and $d\arg L_{11}=-d\theta_\mu/2$. The remaining Jacobians
are those of exponential polar coordinates on the sphere.
Dependence on earlier angles is triangular. In particular
$e^{-C R^2}\le J\le1$ independently of $m$.

Take $W_*=W_\beta(1)$ and $g=g_0$. By the collar maximum,
smoothness at identity and bounded plaquette incidence,
$$
 e^{-C(1+\beta) R^2}\le g/W_*^{6V}\le1.                           \tag{T5}
$$
For $R\le r_0/\sqrt\beta$ this is already enough. We give an
improvement allowing $0<R\le r_0$ fixed. Let $g_{\rm in}(y)$ be the
product of the **relative** weights $W_\beta(U_p)/W_*$ on faces with
no wrap bonds. Let $T(y)$ be the squared coordinate norm on all
chords meeting any other face, including the distinguished variables.
These are $O(N^3)$ coordinates. The same proof gives
$$
     e^{-C(1+\beta)T(y)}\le g/(W_*^{6V}g_{\rm in})\le1.
$$
Define a common scale
$$
 \mathfrak M_R=C_V W_*^{6V}p_{\rm AP}
                 \int_{|y|<R} J(y)g_{\rm in}(y)\,d^m y .           \tag{T6}
$$
It is strictly positive and lies between
$e^{-C(1+\beta)R^2}$ and one times
$C_V W_*^{6V}p_{\rm AP}\,\omega_m R^m$,
$\omega_m=\pi^{m/2}/\Gamma(1+m/2)$.

For $T(y)\le R^2/\sqrt N$ the wrap factor tends uniformly to one
at $\beta\asymp\log N$. The complement costs at most
$e^{-c N^{7/2}}$ of the integral in (T6). Under ball volume,
represent the direction by independent standard normals divided by
their length. The squared length is below $m/2$ with probability
$\le e^{-cm}$ by the Laplace bound. Otherwise the marked squared
length must exceed $m/(2\sqrt N)$, with probability at most
$2^{O(N^3)}e^{-m/(8\sqrt N)}$ by the exponential moment at $1/4$.
An arbitrary radius $\le R$ only decreases the chance. Use (T5)
and (T4) to pay for the change to $J g_{\rm in}$ at cost
$e^{C(1+\beta)R^2}$. The Gaussian representation computes an
ordinary ball volume, with all physical weights retained.

## 3. The size of the missed weight

Write $s=\sigma_2=\sigma_1$ on the even component. Let
$w>0,\ u=Nw,\ v=\min(u,\tau)$ and $N^2 w\to\infty$.
For $j=0,1,2$, uniformly for $0<R\le r_0$ and the indicated scales,
$$
 \boxed{\displaystyle
 \int_{\Omega_R,\ s\le w}H_j\,d\mu_0
       \asymp \mathfrak M_R\,N^j v^{8-j},\qquad
 \int_{\Omega_R} c_0\,d\mu_0\asymp\mathfrak M_R .}                 \tag{T7}
$$
All constants may depend on fixed $\tau,r_0$. In particular
$H_1$ has a power **seven**, and $H_2$ a power **six**, in the
small angular radius. These are the same positive products used by
(O9), with the same deletion height in both cases.

Indeed (F2),(T1) imply $|\theta|_\infty\le C v$ in the low region
and all four soft heights are at most $C v/N$ there.
Consequently (T3) gives $H_j\le C p_{\rm AP} N^j v^{4-j}$.
Integrate with the upper density in §2. For the lower bound take
$v/8<|\theta|_\infty<v/4$. This region has four-volume comparable
to $v^4$ and all four heights lie between $c v/N$ and $w$
since $N v\to\infty$. Keep the good wrap coordinates of §2,
which carry at least half of the transverse integral at large $N$.
This proves (T7) including $j=0$, since $H_0=c_0$.
For the full tube use a threshold exceeding all its soft heights.

By (L8) all the marked scores $B_{M,L'}(w)$ vanish here eventually,
for every $M\ge0$, $L'\ge1$, grid and fixed finite menu. Even
removing every crowding cost does not help because $Q_e\le q_e<w$.
Thus (O9) **restricted to this open tube fails** with a strictly
positive right side for any proposed positive constant. There is no
persistent kernel pair at $h=0$. The extra zero fields are included:
$H_1=0$ there, and any term with $H_2>0$ and $s=0$ still obeys the
upper estimate. No change of normalization at such fields is made.

The obstruction reaches past the specific jets in O. Take a smaller
shell $v'/8<|\theta|_\infty<v'/4$ with
$Nv'\to\infty$, $v'/v\to0$ and $R\le r_0/\sqrt\beta$. Its $H_j$-weight
is comparable to $\mathfrak M_R N^j (v')^{8-j}$ by the same proof.
For any bounded number $k$ of changed links (L12) gives
$$
 \sup_E\frac{g(E)c_0(E)}{g(U)H_j(U)w^j}
       \le C_k(v'/u)^j=o(1),\qquad j=1,2 .                         \tag{T8}
$$
The supremum allows arbitrary axes and amplitudes, adaptive choices
and simultaneous changes, with the original support at the endpoint.
Indeed $s_*\asymp v'/N$, $k/V=o(v'/N)$ and the hard weight cancels
by (L12). Hence a direct lower payment from **one** such endpoint
cannot underwrite the proposed scale there. This conclusion would
not preclude an argument with many disjoint endpoint contributions.
For small $u$, taking $v'=\epsilon v$ with a sufficiently small
fixed $\epsilon>0$ already defeats any prescribed per-endpoint lower
constant for fixed $k$, on a fraction comparable to $\epsilon^{8-j}$
of this tube's low weight.

### 3.1. Absolute size relative to the full integral

For $R$ fixed or $R=r_0/\sqrt\beta$ and $w=N^{-1+o(1)}$,
Stirling's formula gives
$$
 \log\frac{w^j\int_{\Omega_R,\ s\le w}H_j\,d\mu_0}
                  {W_*^{6V}p_{\rm AP}}
        =-18V\log N+O(V(1+|\log R|)).                            \tag{T9}
$$
For fixed $R$ the factor $e^{O(\beta R^2)}$ is negligible even
compared to $e^{O(V)}$. One elementary lower bound for $z_0$ uses
the same tree with all $M$ chords independently within $c/N$ of
identity. The operator change is at most $C c/N$ by the finite
stencil, gap and sign integral. Taking $c$ small, every height is
at least half its identity-link value. This follows from the free
AP lower bound in (F1) and ordinary singular-value perturbation.
Probability Haar contributes at least $(c'/N)^{3M}$ and the density
costs at most $C(1+\beta)V/N^2$ in its logarithm. Thus
$$
 z_0\ge W_*^{6V}p_{\rm AP}\exp[-9V\log N-CV].
$$
Also $z_0\le W_*^{6V}$ and $p_{\rm AP}\ge e^{-CV}$ by the bounded
mean of inverse squared heights on the AP grid in Local §2.
The missed contribution in $z_0$ units therefore has log between
$-18V\log N-o(V\log N)$ and $-9V\log N+o(V\log N)$.

In particular (T7) gives **positive mass**, while (T9) proves this
tube's cost in vacuum units tends to zero. Neither assertion bounds
the fraction it carries of the *full low deletion* from below by
a uniform constant. The global (O9) estimate is undecided.

## 4. Correcting coverage by simultaneous changes

An explicit opening on this chart can be proved without comparing
its absolute volume to $z_0$. For $u=Nw$ sufficiently small, low
starts have $|\theta|_\infty\le C_0 u$. In tree coordinates multiply
**all** wraps in each direction on the left by $L(t_\mu)$ and undo
the tree gauge. For fixed $t$ this defines a global Haar-preserving
bijection by triangular tree decomposition and product Haar. On
the relevant chart it sends $(\theta,y)$ to $(\theta+t,y)$. The
change is coherent on $4N^3$ bonds, outside the bounded local class.

Pack at least $c_\tau u^{-4}$ disjoint boxes of radius $C_0 u$
in the region $\tau/2<|\theta|_\infty<\tau$, by a Cartesian grid
of spacing $3C_0 u$ in one fixed subcube. Use their centers as the
shifts. Each output has $c_0\ge c_\tau p_{\rm AP}$ by (T1)–(T3).
For $T(y)\le R^2/\sqrt N$ in §2, or throughout when
$R\le r_0/\sqrt\beta$, both densities are comparable to
$W_*^{6V} g_{\rm in}(y)$. Every such low start therefore satisfies
$$
      w^j g(U)H_j(U)\le C_\tau u^4 g(U')c_0(U'),\qquad j=1,2 .
$$
Integrate with the actual weights and sum over the disjoint images.
The factor $u^{-4}$ on the left improves $u^4$ to $u^8$.
The part failing the transverse cut costs
$O(e^{-cN^{7/2}}\mathfrak M_R u^8)$ by the upper proof of (T7).
Consequently
$$
 w^j\int_{\Omega_R,\ s\le w}H_j\,d\mu_0
       \asymp u^8\int_{\Omega_R}c_0\,d\mu_0 \qquad (u\to0).        \tag{T10}
$$
The lower comparison is from (T7). The Lean theorem
`Opening1655.packing` proves the disjoint-payment implication on
the actual link law for such a family of measurable equivalences,
with the whole vacuum on the right. The charts, disjoint boxes and
numerical hypotheses are paper inputs. The restriction on the
right in (T10) uses that every image remains in $\Omega_R$.

### 4.1. Leading constant at small angular radius

For $u\to0$, $Nu\to\infty$ and $R\to0$ one obtains more precisely
$$
 \frac{w^j}{u^8\mathfrak M_R}
       \int_{\Omega_R,\ s\le w}H_j\,d\mu_0
      \longrightarrow e^{\mathcal L(0)}
                    \frac{32\pi^2}{8-j},\qquad j=0,1,2 .          \tag{T11}
$$
Here $\mathcal L$ is the limiting function in (F4).
Change variables $\theta=u x$. Uniformly for bounded $x$,
$\sigma_i/w=|x|/2+O(u^2/N^2+R/(Nu))$ for the first four slots,
and $H_4/(N^4p_{\rm AP})\to e^{\mathcal L(0)}$ by (T1),(F4).
The low set lies in a fixed bounded $x$-region and converges
outside the null sphere $|x|=2$. The transverse integration divided
by (T6) contributes a relative $1+o(1)$ for the wrap weights by §2,
uniformly over angles. The radial integral is
$2\pi^2\int_0^2 r^3(r/2)^{4-j}dr=32\pi^2/(8-j)$.
This calculation concerns a shrinking part of the actual gauge law.
It supplies no asymptotic for the unrestricted scalar.

## 5. Separating out a much larger family of missed configurations

The following removal from (O9) needs no one-link motion, Fourier
determinant estimate or smooth parametrization. It works at every
holonomy. Write $E(\eta,t)$ for fields on which at least a fraction
$0<\eta\le1$ of all plaquettes have corrected fundamental chord at
most $t$. Consider first $B=0$. For every fixed $j$,
$$
 \int_{E(\eta,t)}H_j\,d\mu_0
 \le W_*^{6V} C^V\,\beta^{-3m'/2}
             \min(1,t\sqrt\beta)^{3\eta m'},\qquad
             m'=3V-3N^3,\quad\beta\ge1 .                           \tag{T12}
$$
For the same absolute estimate any fixed background is allowed.
The constants are uniform. For the proof choose one axis and one
omitted outgoing slice along it. Use all plaquettes involving this
axis outside that slice. A uniformly random choice retains each
face with probability $(1-1/N)/2$, so some choice retains at least
$\eta m'$ small faces. For any fixed choice condition on all bonds
along the axis and all transverse bonds on the initial slice just
after the omitted slice. Replace the other transverse bonds, slice
by slice, with the indicated corrected plaquettes. This map is
triangular, via multiplication, possible inversion and a fixed
central sign at each step. Thus under product Haar the $m'$ retained
faces are independent Haar. This statement is made **before**
insertion of any physical weight.

Drop the other relative face weights, all $\le1$, and use
$0\le H_j\le1$. On each retained face at chord $r$ the relative
weight is at most $\exp(-\beta r^2/2)$ by the trace and collar
maximum. Its integral is $\le C\beta^{-3/2}$ by the Haar radial
density. With $r\le t$ it is also $\le Ct^3$. Sum over the
$4N$ choices and at most $2^{m'}$ subsets, proving (T12).
If the low event is included the same upper bound holds.

Two useful scales follow.

1. Purely by the elementary $z_0$ lower estimate of §3.1, taking
   $t=N^{-b}$ with $b\eta>1$ gives
   $\int_{E(\eta,t)}H_j\,d\mu_0\le e^{-cV\log N}z_0$.
   The entire tube lies there for e.g. $b=3/2,\ \eta=4/5$ at
   large $N$, by the bounded sum of squared face chords.
2. If using the pinned untwisted
   [AP pressure (3)](../../overlap_adjoint_20261205/overlap_spin_pressure_dec25.md)
   at $m=0$, $N=32\cdot3^i$, $\beta/\log N$ in a fixed compact positive interval (lines 69–101), its lower estimate implies $z_0/G_0\ge e^{-CV}$,
   where $G_0=\int d\mu_0$. For $G_0$ use the same tree lower
   argument with chord size $c/\sqrt\beta$, yielding
   $G_0\ge W_*^{6V} e^{-CV}\beta^{-3M/2}$. Hence
   $$
     \int_{E(\eta,t)}H_j\,d\mu_0
        \le e^{CV}\min(1,t\sqrt\beta)^{3\eta m'} z_0 .             \tag{T13}
   $$
   Here $(M-m')\log\beta=O(N^3\log\beta)=o(V)$.
   At any fixed $\eta>0$ choose $t=c_\eta/\sqrt\beta$ with
   $c_\eta>0$ sufficiently small for an $e^{-cV}z_0$ bound.
   This stronger comparison uses the original pressure argument
   and all its inputs. No AP pressure input is used in (T1)–(T12).

Accordingly one may restrict the proposed (O9) lower estimate to
$\{s\le w\}\setminus E(\eta,t)$ at either scale. Indeed on this
part combine that lower estimate with (O8) over the full law.
For $j=1,2$ and $w\le1$ the omitted part costs at most the errors
above after multiplication by $w^j$. The remaining event still
contains potentially delocalized modes, near-kernels and crowded
local bands. A lower estimate there is a genuine missing condition. Membership in the removed event alone does not imply any failure of local opening.

The pressure input also sharpens the normalization in (T9) when
$N=32\cdot3^i$, $\beta\asymp\log N$.
The upper estimate (T12) at $j=0,t=2,\eta=1$ and the lower estimate
in step 2 place $\log(z_0/W_*^{6V})$ at
$-(9/2)V\log\beta+O(V)$. From (T6)–(T7),
$\log(\omega_m R^m)=-18V\log N+9V\log R+O(V)$ for the two radii
in §3.1. Thus
$$
 \log\frac{w^j\int_{\Omega_R,\ s\le w}H_j\,d\mu_0}{z_0}
 =-18V\log N+\tfrac92 V\log\beta+9V\log R+O(V).
                                                                    \tag{T14}
$$
The correction terms cancel up to $O(V)$ for $R=r_0/\sqrt\beta$.
