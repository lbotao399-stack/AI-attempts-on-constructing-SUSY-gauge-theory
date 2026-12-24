# One fixed physical normalization and the simultaneous ultraviolet trajectory

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Adjoint overlap C16. Li Botao, operator.
OpenAI Codex GPT-6 /root, 24 December 2026 UTC.
Use [reset (1)–(7)](overlap_occupied_reset_dec24.md)
through **afd7d4a15578cecbae0be4bbc6223d7e3ec56148**,
[screening (8) and §5](overlap_occupied_screening_dec24.md),
and [November §122.1, (122.1)–(122.3)](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02).
The fit below is an exact Wilsonian condition on an
integrated coefficient of the massless microscopic
theory. It includes a separated mass reading of
the original Majorana measure.

## 1. Physical data and the measured coefficients

Fix $L=3^k$ as in reset §1, then $h$ and a sufficiently
large provisional reference $x$. Fix
$n_0=32\cdot 3^{j_0}$, $j_0\ge1$, as in wave §1,
large also for the comparisons below. The terminal
spacing is $a_0=1/n_0$ in the original length unit.
For physical side $3^i$, $i\ge0$, take
$$
 a_s=\frac1{n_0 L^s},\qquad n_s(i)=\frac{3^i}{a_s},
        \qquad 0\le s\le N,\quad N\ge1 .
$$
Here $n_0$ alone always denotes the fixed reference
side, whereas $n_0(i)=3^i n_0$ is the actual terminal
side. The side in the step estimates is $n_s(i)$.
Thus the microscopic spacing is
$(32\cdot3^{j_0+kN})^{-1}$. Gauge links are
periodic, spin periodic in space and antiperiodic
in time, with trivial center background.
Choose the physical data
$$
   \beta_0=x_*,\qquad W_{\pi/n_0}=0,\qquad
       \mathfrak m/a_N=0\quad\text{at distance }1/3.                \tag{1}
$$
The terminal wave and gauge momenta in physical
units are $\pi$ and $2\pi$. The same $x_*$ will
work for all these volumes and depths. The
reference $x$ fixes the thresholds. We allow
$x_*$ to vary in a fixed interval about $x$
without changing them. The exact mass condition
uses the two-spin prescription below.

Here is a reading of the gauge coordinate in
(1) from the blocked density itself. Use the
auxiliary integral of stationary §1 after
the physical fields, with the actual $\beta$
at each step. Start $u_N=6n_N(i)^4(\beta_{\rm bare}
+\log w(1))$ for the original density, restoring
the constant of startup (1) once. At the terminal weak links write
$\mathcal H_0(U)$ for its resulting ket density
relative to probability Haar, including its
normalization. Near identity all indicators
are one, all repairs are inactive and the
assigned gas is empty. The scalar projection
on the paired reference line is
$$
 \langle\Psi_H,\mathcal H_0(U)\rangle
  =\exp\{u_0-\beta_0 S_{\rm cl}(U)-S_{\rm loop}(U)
                 -I_0(U)+(R_0)_\emptyset(U)\}.
$$
Indeed a nonempty monomial in the excitation
letters kills this pairing, also in product
with the displacement exponential. Here
$S_{\rm loop}$ is the retained unscaled
gauge row and $I_0$ the prescribed occupied
scalar. The line is normalized and there
is no pairing with the physical plus bra in
this definition. For $G_{q_g}$ use the
normalized Hessian (4) of reset on functions
near identity. Then
$$
 \boxed{\displaystyle
   \frac{G_{q_g}\big(-\log\langle\Psi_H,\mathcal H_0\rangle
                          -S_{\rm loop}-I_0\big)}
        {G_{q_g}(S_{\rm cl})}=x_* .}                                \tag{2}
$$
The denominator is bounded below by reset
§3. The subtraction rows and the metric are
determined by the microscopic germ and
stationary rules **before** tuning the
coupling. The response of the unremoved
scalar remainder is exactly zero. The
two-excitation coefficient divided by the
same line coefficient at identity is the
projected two-leg kernel in wave (1):
the retained displacement vanishes there.
This gives the fermion condition in (1) as
an actual finite-mesh reading as well.

The coupling in (2) is dimensionless in
four dimensions. The unit color direction
and the clover response are those of
screening §1 and reset §3. No free change
of an action reference can satisfy (2)
at arbitrary inverse coupling, since the
whole residual response has to vanish.
The auxiliary kernel changes the variables
used to define that response. For the
physical partition, or an original word
formed before the insertion, the full
coarse integration still uses the physical
bra. Each inserted gauge law integrates
to one, and the auxiliary transfer,
including its wave, leaves that bra unchanged
on every ket. In particular this condition
does not replace any measured triple link
or physical blocking noise by the smooth
column. The effective action here is for
the auxiliary integration.

## 2. Solving all levels together

Put $x_s=x+s\ell$, $r_s=x_s/(1+\log x_s)^{30}$,
and set $m_j=u_{g,j}+u_{f,j}$ here for the
**stationary increment**, not a mass.
Use the prescribed history from the bare
cutoff on the chosen period and let
$$
        c_s=x-\sum_{\substack{0\le j<s\\\mathrm{levels}}}m_j .
$$
By screening §5, $3x_s/4\le c_s\le3x_s/2$,
uniformly in $N,i$. The ratios of the unrounded radii in one step
are bounded by $(1+\ell/(x_s\log x_s))^2$,
and the ceilings give $b(x_{s+1})\le2b(x_s)$
after delay. Since $n_{s+1}(i)=L n_s(i)$ one choice
of $n_0$ suffices for every geometric condition.

For a trial vector $\boldsymbol\beta$ take
$|\beta_j-c_j|<3r_j$ for $0\le j\le N$.
These disks lie strictly within the real
bands of components (1), with the prescribed
imaginary allowance. At the bare level use
the actual plaquette coefficient
$$
               \beta_{\rm bare}=\beta_N-2\kappa,\qquad
                       m_{\rm bare}=0 .                             \tag{3}
$$
Here $\kappa$ is the slope of the original
collar as in startup §1. Use its exact
startup (1) with $y=x_N$, so the Wilson
coefficient entering the calculation is
$\beta_N$. After increasing $x$, startup
(2) satisfies the input bounds of reset §1
for $x_{N-1}$. It has the required short
zeros. On a trial vector perform the array
updates from the fine end using the trial
coupling at each input, keeping the scalar
shift discrepancy as a separate equation.
Reset (1) and its adjacent-level estimate
give reentry for **every** such trial.
The stationary history, clipping tests and
priorities stay fixed. In this way
$\Delta_j(\boldsymbol\beta)$ depends only
on $\beta_{j+1},\ldots,\beta_N$. It is
holomorphic there by composition of the
updates: every finite list uses fixed tests,
parameter-independent domains and dominated
holomorphic integrals, and the estimates of
reset §4 give locally uniform convergence of
the full lists and fits on the finite polydisk.
In particular
$$
        |\Delta_j|\le d_j=C_{L,h}/S_{x_j}.
$$
Trial updates need not yet be the consecutive
integrals of one density. The equations that
make them so are
$$
 \begin{aligned}
   \beta_j &= \beta_{j+1}+m_j-\Delta_j(\boldsymbol\beta),\\
   \beta_s &=\Phi_\delta(\boldsymbol\beta)_s
        = c_s+\delta+
             \sum_{\substack{0\le j<s\\\mathrm{levels}}}
                                \Delta_j(\boldsymbol\beta),
                   \qquad \delta=x_*-x .                           \tag{4}
 \end{aligned}
$$
The second line includes $\beta_0=x_*$.
Taking adjacent differences proves equivalence.

Here are uniform quantitative estimates. With
$Z(v)=1+\log v$ increase $x$ so that
$400 d_j Z(x_{j+1})^{32}\le\ell$ at every
level. This follows from
$Z(v+\ell)^{32}/S_v\to0$. Since
$(v/Z(v)^{30})'=Z(v)^{-30}(1-30/Z(v))$
and $\log(x_{j+1}/x_j)\ge\ell/x_{j+1}$,
$$
 \begin{aligned}
   4d_j&\le r_{j+1}-r_j,\\
   400 d_j/r_{j+1}
      &\le Z(x_j)^{-1}-Z(x_{j+1})^{-1},\\
 \sum_{\substack{j\ge t\\\mathrm{levels}}}d_j/r_{j+1}
      &\le 1/(400 Z(x_t)).
 \end{aligned}                                                       \tag{5}
$$
Use $|\delta|<r_0/8$. On the closed disks
$|\beta_s-c_s|\le r_s$ the right side of
(4) has distance at most
$r_0/8+(r_s-r_0)/4$ from $c_s$.
For a unit direction in the ordinary maximum
norm of complex vectors, the disk of radius
$r_{j+1}$ about each point of a segment in
this polydisk stays inside the larger domain
of $\Delta_j$ on all its input variables.
Cauchy's estimate and (5) give a Lipschitz
constant at most $1/400$ for $\Phi_\delta$.
Iteration from $\boldsymbol c$ converges
geometrically to the unique fixed point in
these disks. The error after $k'$ iterations
is at most $400^{1-k'}\|\Phi_\delta(\boldsymbol c)
-\boldsymbol c\|_\infty/399$. The limit is
holomorphic in $\delta$, real on the real
interval. In particular for two displacements
in this disk,
$$
 \left\|\boldsymbol\beta(\delta_2)
        -\boldsymbol\beta(\delta_1)
        -(\delta_2-\delta_1)\mathbf1\right\|_\infty
       \le |\delta_2-\delta_1|/399 .                                \tag{6}
$$
To obtain (6) first bound the uncorrected
difference by $400|\delta_2-\delta_1|/399$
and then substitute it back in (4).
Every real terminal target thus determines
a strictly increasing bare coordinate with
a two-sided response bound. The physical
coefficient in (3) is positive for every
depth after delay. All couplings remain in
their required input bands. Now the first
line of (4) identifies every output coupling
with the actual next input. This realizes
one consecutive calculation, all the way
to (2).

## 3. The mass component and a common real target

The exact mass insertion in the centered
variables is the same-type pair in
[occupied words (4)](overlap_occupied_words_dec24.md),
together with its specified source conversion.
At zero bare mass, charge zero modulo four
holds on every admitted rank, including
accidental extra null directions. The charge
is the number of creators minus the number
of removals relative to the filled state.
A same-type bilinear has charge $2$ or $-2$.
The projected changes obey this selection
individually, all contractions remove opposite
types, and the displacement, gauge integration,
even logarithm, extraction of the scalar and
real wave preserve it. Thus the two same-type
quadratic mass coordinates remain identically
zero in the local recursion, including terms
obtained from higher degrees. At zero momentum
the opposite-type constant also vanishes in
the short lifted action by lifts (1).
The remaining first derivative and the affine
gauge Hessian have precisely the two coordinates
fixed in reset. In particular one does not use
a fundamental-representation gauge selection
rule to exclude an adjoint Majorana mass.

For the independent physical condition in
(1), use the two-spin traces and centered
differences of [the Ward prescription](ward_mass_response.md)
**bfeb3590a2e32586bb552a71563ea9ea547b0acd**
with $t=(3a_N)^{-1}$, now the sink time.
Every integer $3\le t<n_N(i)/2$ is permissible
in the following argument. The [fixed-distance
residues](fixed_distance_ward_volume.md)
**de226220e090f1900c02f9c4ab9d61177ef32bfa**
show at fixed microscopic side that the
undivided $c_2,\tau_1$ are entire in
$\beta_{\rm bare}$ after the common constant,
and neither is identically zero. They use
the literal collar, one original Majorana
and the same thermal sign. Only this
nonidentity statement from the fixed-side
limit is needed. By (6) neither composition
with (3) can vanish identically as a function
of $\delta$ on the above disk. The real
exceptional values of $\delta$ for all
depths, side choices and sink times form
a countable set. Choose once and for all
a real $\delta$ in $(-r_0/8,r_0/8)$ outside
this set. One can further avoid any countable
union of such zero sets within a smaller
open interval.

The original thermal normalization is strictly
positive at each finite cutoff by
[measure §5](measure_and_chiral.md).
At separated sites the two-row same-chirality
contact vanishes on invertible fields, and the
two-row cofactor on a singular field is zero
by the quaternionic and index constraint
as in the Ward prescription. Thus
$$
   c_1=s_2=\tau_2=0,\qquad
   c_1\tau_2-c_2\tau_1=-c_2\tau_1\ne0,\qquad
   a_N^{-1}\mathfrak m
    =a_N^{-1}\frac{s_2\tau_1-s_1\tau_2}
                       {c_1\tau_2-c_2\tau_1}=0.                    \tag{7}
$$
This selection uses the very same bare
coupling that solves (2). There is no
subsequent adjustment of the bare law.
No lower bound uniform in volume for the
Ward determinant follows from (7).

## 4. What is uniform over the finite histories

For each depth and side the full answer
for the microscopic gauge parameter is
$$
  \beta_{\rm bare}=x_*-2\kappa
        -\sum_{\substack{0\le j<N\\\mathrm{levels}}}(u_{g,j}+u_{f,j})
        +\sum_{\substack{0\le j<N\\\mathrm{levels}}}
                          \Delta_j(\boldsymbol\beta).               \tag{8}
$$
The two sums keep both the regulator constants
and the actual coupled corrections. At fixed
$i,N$ no limiting prescription occurs in the
coupling inversion. All admitted pairs $(i,N)$
use the same physical target and the same rule;
the solution allows finite-volume dependence of
the bare coefficient. Any single choice of side
per cutoff, including an expanding diagonal,
uses one bare action at that spacing.
No equality with the older prescribed logarithm
plus an exponentially small perturbation is
assumed.

For $j\ge s$ the bound on the correction is
$d_j\le C_{L,h}/S_{x_s}$. On an interval of $m$
steps, (4) gives
$$
 \left|\beta_{s+m}-\beta_s+
       \sum_{\substack{s\le j<s+m\\\mathrm{levels}}}
                                  (u_{g,j}+u_{f,j})\right|
           \le C_{L,h} m/S_{x_s}.                                   \tag{9}
$$
The corresponding sensitivities have the
summable tail (5). Indeed (6) bounds the
derivative of the vector by $400/399$ in
maximum norm. The line estimate giving (5)
then yields
$$
  |\partial_\delta(\beta_{s+m}-\beta_s)|
    \le \frac{400}{399}
        \sum_{\substack{s\le j<s+m\\\mathrm{levels}}}d_j/r_{j+1}
    \le \frac1{399 Z(x_s)}.
$$
The changes of wave
normalization obey
$$
  \sum_{\substack{s\le j<s+m\\\mathrm{levels}}}|z_j|
       \le \frac{C S_{x_{s+m}}}{L h^2}
              \left\{\frac1{x_s}
                    +\ell^{-1}\log(x_{s+m}/x_s)\right\}.
$$
Here $w(v)\le S_v/v$ and the inverse linear
sequence is bounded by its first term plus
the integral. Also $|z_j|\to0$ uniformly
with $j$, so for each $\epsilon>0$ the product
of the wave factors per letter, or its inverse,
is bounded by $C_{\epsilon,L,h}L^{\epsilon m}$
on any such interval: for large $j$ use
$|z_j|\le 2\epsilon\log L$, and the finite
earlier product is bounded independently of
depth. This estimate alone does not make
the wave logarithms summable.

At real data the total scalar consists of
the microscopic $6n_N(i)^4\log(e^{\beta_{\rm bare}}w(1))$
and the sum of (7) of reset. At an intermediate
level $s$ the removed terms, divided by
$n_N(i)^4$, satisfy the absolute bound
$$
  6|\beta_{\rm bare}+\log w(1)|
   +C_{L,h}\sum_{\substack{s\le j<N\\\mathrm{levels}}}
                     L^{-4(N-j)}(1+\log x_{j+1}).
$$
All remaining Haar integrations, the reference
ket, the full even arrays and the exceptional
packings are still present. For example the
partition function is the exponential of the
removed scalar times the integral of the
terminal expression against the plus bra and
the normalized link and tag laws. The density
used in (2) has a smooth representative near
identity: in the last integral before holding
the terminal links fixed, the kernel depends
on them by its smooth bond law, and the
auxiliary transfer uses only the raw fine
links and the unaltered terminal links there.
At a fixed finite cutoff its coefficients are
differentiable under that integral on the
weak neighborhood, or by the held-coordinate
calculation of components. Thus (2) uses the
actual continuous density there even if
identities of kernels were stated away from
Haar-null boundaries.

These are unmarked trajectory and normalization
statements. They do not bound the ratio of an
arbitrary marked integral to the terminal
partition, prove a continuum soft-mass
identification or construct a limit of local
observables.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
