# Ward determinants at three physical separations

OpenAI Codex, 2027-01-01. D01.2. Apply the
[separated test argument §§2–4](../../research/mass_gap_d01_vanishing_sea_mass_20261229/ward.md)
and [disk estimate §3](../../research/mass_gap_d01_common_residual_trajectory_20261229/weight.md)
using [currentbound](currentbound.md). Use first-history
units and depth $n$ as there. Put $r=\rho_0$ of
trajectory, with $2r$ also satisfying calibration §3
at side one. A single smooth $\varphi$ on the ball
$K=\{|y-r e_4|\le r/4\}$ will be specified below.
Use $f=\varphi(\cdot/R)$ with $R=1,2,d$ on side $d$.
Use the six entries of calibration §1, with factors
$a^{-7}$ on $c_i$ and $a^{-8}$ on $s_i,t_i$,
denoting these entries by bars. Thus
$\bar\delta=a^{-15}\delta,\bar P=a^{-16}P$.
The normalized weights of conditioning give exactly
the same quotient. Use the original unnormalized
weights for linear evaluations here.

## 1. An upper disk

At fixed period on a disk $|U|\le r_d$ of fixed
positive radius, $U=m/b_n$, the six barred entries
are holomorphic and bounded by $A_N\le E_N$.
Indeed choose a smooth compact probe $w$ of integral
one in a sufficiently small ball at zero. Translate
the **bare** law simultaneously over the lattice.
The two-position weight
\[
             {w(y) f(x-y)\over a^4\sum_{z\in a\Lambda}w(z)}
\]
gives the exact same reading with the second site
now summed too, both measures using $a^4$. Propagate
the spin transition on both variables. In the
divergence move the centered difference onto $f$
with a minus and divide by $a$. The replacement
by its first derivative costs $O_d(a^2)$ in every
fixed smooth norm. The supports including all
stencils are disjoint, so the only ordinary change
from centered to raw is a common $1-m$ by sea §2.
Disjoint smooth box cutoffs and Fourier expansion
in both variables reduce this bound to separated
product tests. Integration by parts to any fixed
order plus ten pays the summation in eight dimensions.

Here are details of the analytic estimate on those
products. Strip off the common pure scalar as in
seastop §1. At level $j$ the positive-order pure
increments cost $C |U|\ell^{-.99j}$ by charged
§§1–2, returning the linear radius as well.
Use smaller radii within the one of charged.
The unperturbed reference singletons cost
$C\ell^{-.49j}$ per root for bounded smooth
profiles by columns §3 and profiles (2).
For a singleton with positive mass order the
homogeneous bound is $\ell^{.51}$ by profiles
(3), and the additional terms cost
\[
        p_j C |U|\ell^{-.99(j+1)}
         (C\ell^{-.49(j+1)}+G_{j+1})
\]
where $G_j$ is that positive-order cost and
$p_j\le C_\ell\ell^{.01j}$. These estimates use
the summed absolute Taylor norm, including all
contractions in the mass series as in seastop §2.
The geometric sums are valid by decreasing the
radius with $\sup_j p_j\ell^{-.99j}<\infty$.
Dividing by $\ell^{-j}$ leaves a summable ratio
$\ell^{-.49}$ and bounded forcing, giving
$G_j\le C |U|\ell^{-j}$. Parity excludes single
scalars. For a join, the fixed positive separation
costs $\exp(-c\ell^{19j/20})$ at large $j$ by
fixed §2, also through the intervening mass
positions since the union still traverses the
separation. Use the spare cover on the first join.
From there the even linear estimate and volume
sum lose at most $C\ell^{Cj}$, so all joined
terms, including numbers, are bounded. No
evaluated diagonal preimage survives this
separation.

At the fixed bottom the vacuum at zero has the
compensated bound of vacuum (5). The perturbation
after scalar removal is $O_d(|U|)$ there by
the absolute exponential estimate of seastop §2
with the fixed-radius expansion above. Take
$r_d$ small enough to preserve half the lower
bound, also within the fixed-input disk of
charged (3). Division costs a fixed constant.
Use (1) of currentbound on both arguments to
obtain $A_N$, enlarged to at least one for the
finite set of readings. The proof takes no
absolute value of an inverse mass on a singular
stratum.

## 2. Isolating the lower margin

At zero mass divide each $\bar c_2,\bar t_1$ by
$b_+ b_-$, the product of the scalar actions of
$B_n$ on the two contractions $\chi_\eta=P_\eta
\gamma(F)X$, $\eta=\pm$. Each action is scalar.
Indeed the two characters modulo six are distinct.
On each Weyl space an endomorphism is a scalar
plus three generators of the corresponding duality.
Even axis flips exclude a scalar coupled to a plane
and separate complementary pairs of planes.
A proper exchange of complementary planes selects
their indicated duality, and proper signed
permutations identify all three coefficients.
The orbit prescription of kinetic §1 and the
averaged root in columns §3 have these symmetries.
The same reasoning applies to dual rows and
changes of reference level. Thus each modulus
and reciprocal costs $\le E_N$ by currentbound (1).

In first reference fields let $C^{d,n}$ be the
$\ell_2$ test on $\chi,\chi$ and $D^{d,n}_\eta$
the $\ell_1$ test on the physical divergence of
$\gamma_\mu\chi_\eta$ against $\chi_{-\eta}$,
with the preceding translation average. At zero
only opposite input chiralities contribute. Then
\[
 {\bar c_2\over b_+b_-}=C^{d,n},\qquad
 {\bar t_1\over b_+b_-}
     =\sum_\eta {D^{d,n}_\eta\over 2-\alpha_\eta}
                                    +O_d(E_N a^{1/20}).             \tag{1}
\]
Indeed take the first conserved direction of
fixed §3 in each chirality, normalizing its bare
coefficients as $S_\mu^\eta+\alpha_\eta T_\mu^\eta$.
There $|\alpha_\eta|\le1/4$ after increasing $\ell$:
the effective coefficients of supercurrent §3 have
$p=(1,0)+O(1/\ell)+o(1)$ by the geometric error
in fixed §3 and the nonzero cubic denominator there.
The reference norm of this bare combination in
$a^{-7/2}$ units is at most $C|B_n|$. The separated
divergence of its normalized direction costs
$O_d(a^{1/20})$ by fixed §3, also after summing
the smooth tensor expansion of §1. The constants
use finite test seminorms by the separated
traversal in fixed §2. Apply $S=\gamma_\mu\chi-2T$
and divide by the product. The $O(a^2)$ change
of derivative fits the displayed error.

Take the separated first-history limits of fixed
§2, also retaining the coefficients
$h_\eta^d=\lim(2-\alpha_\eta)^{-1}$ with
$|h_\eta^d-1/2|\le1/14$. The two limits of (1)
are continuous linear functionals $C^d,H^d$
where $H^d=\sum h_\eta^d D_\eta^d$.

## 3. Six nontrivial functionals

For every sufficiently large selected $d$,
each of $C^d,H^d$ on each of the three rescaled
test spaces is nonzero even on tests in the
interior avoiding any prescribed finite set.
We give the argument because a local estimate
alone does not reach distances of order $d$.

First use fixed §2 at a high fixed level $q$ on
two smooth nonnegative tests in small balls at
$\pm e_4/4$ in those units. By wick (2) and
the spin traces of calibration §3 the free
$\ell_2$ test has kernel a nonzero multiple of
$y_4 |y|^{-8}$. The two divergence traces are
equal nonzero multiples of $|y|^{-8}$ since
$\operatorname{tr}\Gamma\gamma_\mu\gamma_\nu=0$
and $\partial_\mu(y_\mu|y|^{-8})=-4|y|^{-8}$
after summation. The common field units and
order sign do not affect nonvanishing. Apply
the short estimate with the extra factor $a_q$
on each physical derivative. Its errors go to
zero as $q$ increases, uniformly for the indicated
two coefficient disks. Return to the first
reference by the two scalar actions of §2.
Take $q$ so the separation is below $r/10$
and both radii below a tenth of the separation.
The result persists on all late selected fixed
periods by the four-space convergence in fixed
§2, with a positive time gap.

To translate this test use the fixed-period
limiting positivity on separated singles of
fixed §2. Their simultaneous translations are
continuous by the exact lattice translations
and separated smooth test bounds. Reflection
is an invertible antilinear operation including
the odd phase. For any finite list in $|t|<e$,
the matrix
\[
   K_{ik}(t)=\omega_d((\Theta T_{t/2}F_i)(T_{t/2}F_k))
\]
has positive kernel $K(s+t)$ on $e<s,t<d/2-e$.
For each scalar quadratic form $k$ use forward
differences of orders $j,j+1$ in that inequality.
In the limit $k^{(2j)}\ge0$ and
$|k^{(2j+1)}|^2\le k^{(2j)}k^{(2j+2)}$.
Taylor through $2j+1$ at $t$ with steps $\pm b$
has two nonnegative remainders. Hence
$k^{(2j)}(t)\le(2j)! b^{-2j}(k(t+b)+k(t-b))/2$.
This gives factorial bounds locally, and thus
analyticity by Taylor and polarization. Include
profile derivatives as separate tests.

For two profiles the translated relative weight
is $\int p(y+z)q'(y)\,dy$ by translation, also
for the divergence after parts. Choose $e$
between their radii and half the initial gap
between centers. The analytic time interval
contains the initial separation and neighborhoods
of $r,2r,rd$. Near each target center the relative
support fits strictly inside the intended ball.
Neither analytic test can vanish on such an
interval. To avoid finitely many points choose
a smaller interval excluding their rescaled
time coordinates, and first partition the two
small profiles in time into arbitrarily thin
slices. Some pair has nonzero initial value
by bilinearity, including the differentiated
partition in the divergence. Shift this pair
to make its full time support fit, using
analyticity again. Rescale back to $K$. This
proves the claim.

## 4. The disk used by the positive sequence

Suppose the single $\varphi$ detects all six
functionals on this tail. At fixed $d$ choose
$c_d>0$ below half the least absolute limit.
Set
\[
 D_N=\min(1,c_d^2 |b_+b_-|^2),\qquad
 \sigma_N=r_d D_N/(32 A_N^2).
\]
At the center $\bar c_1=\bar s_2=\bar t_2=0$
by calibration §1, including the singular
strata. Thus $|\bar\delta(0)|\ge D_N$ and
$\bar P(0)=0$ by (1) eventually. On the half
disk each entry changes by at most
$2 A_N |U|/r_d$ and each determinant by at most
$8 A_N^2 |U|/r_d$. On $|U|\le\sigma_N$ this gives
\[
 |\delta|\ge \tfrac34 a^{15}D_N,\qquad
 |M/a|=|\bar P/\bar\delta|
                 \le {16 A_N^2\over r_d D_N}|U| .                  \tag{2}
\]
In particular the quotient costs at most one
there, its derivative at most $2/\sigma_N$
on the half disk. The three reciprocal margins
$D_N^{-1},\sigma_N^{-1},r_d^{-1}$ cost $\le E_N$.
Seastop (1) puts $0\le m\le a\rho$ inside the
quarter disk on a late plateau tail, by sea (2).
All three physical residuals are thus bounded
by $E_N\rho$. These estimates use all six
massive entries with the full $B-2m\chi$
of calibration §1 and its response §2.
No charged zero at $U=0$ is imposed away
from zero.
