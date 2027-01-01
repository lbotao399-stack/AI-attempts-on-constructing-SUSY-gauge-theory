# Returning to the fitted all-antiperiodic trajectory

The result below is for the zero bare mass trajectory of C16.
The [charged comparison](columns.md) treats a neighborhood of it.
Use the hypotheses, symbols, and order of choices of
[Reset §1](../overlap_adjoint_20261205/overlap_occupied_reset_dec24.md), [Trajectory §§1–2](../overlap_adjoint_20261205/overlap_occupied_trajectory_dec24.md) with
[the four signs](../overlap_adjoint_20261205/overlap_antiperiodic_hierarchy_dec25.md) and
[Fitted calibration §1](../overlap_adjoint_20261205/overlap_fitted_calibration_dec25.md). All estimates
here are for the [reassembled arrays](assembly.md).

## 1. Closing the one-step estimates

Put $w(x)=\tau(x)/\sqrt{x+\ell}=g t'$, and let the incoming
regular and exceptional norms be at most $16w(x)$. Assume the
short scalar zeros, projected two-leg zeros and covariance of
[Inherited §1](../overlap_adjoint_20261205/overlap_occupied_inherited_dec24.md). Use all the finite reserves in that
proof, including the two distance moments. At an isolated principal
occurrence its full guarded list sees $X=V=V_*$ and $U_*=U$.
After cutting long paths this equality holds on the entire Taylor
interpolation used there, since its argument bound is
$C_L(1+b)^C t$ inside the prescribed stencils. For the full kernels
the long remainder has its own cut gain. This separates two uses
of the proof.

* At zero incoming regular correction, the two surviving cumulants are
  evaluated on the original stationary chart. In particular the mixed
  covariance of [Mixed §§1–2](../overlap_adjoint_20261205/overlap_occupied_mixed_dec24.md) is present. The affine
  Gaussian center alone would miss the quadratic stationary
  displacement. Insert these same two cumulants with their common
  tree choices in [Generated §§2–3](../overlap_adjoint_20261205/overlap_occupied_generated_dec24.md). The derivative
  and support estimates verified in assembly give its (1),
  $C_{L,h}\{g^2(1+b)^j+g^3(1+b+S_y)^j\}=o(w(x)/L)$.
  Indeed $w(x)/g^2=\sqrt{y/x}S_x$ and $g S_y^k\to0$ for fixed $k$.
  At this order every nonempty exceptional input needs a seed.
* For the linear principal occurrence the comparison product is
  empty. Use the complete open and contracted lists of Inherited
  §§2–4. After the $L^4$ possible preimages, four or more open or
  decorated slots leave at most $C_A L^{-2}$ and a contracted pair
  at most $C_A/L$. For a scalar the affine zeros and the three
  polarizations in Spin Gaussian §5 leave $L^{-5}$ per preimage.
  For two open slots use the signed sum of short projected symbols
  with its zero value and first jet. Inherited §4 aligns them with
  the same lifts before taking the norm. The unperturbed symbol and
  the coefficient of every principal path are unchanged on these
  guards. This gives the $C_A/L$ term, with $C_A$ chosen before $L,h$.
  Large covers $n^3\ge L$ use the spare exponential in $n$. Terms
  with derivatives of the clipping, the covariance, a nonprincipal
  sensitivity, a failed guard or a long decoration have their
  $o_{L,h}(1)$ relative gain from Inherited §2 and assembly §§3–5.
  The other terms involving the incoming regular family cost $pg$
  times its norm. The resulting bound is
  $(C_A/L+o_{L,h}(1))\|E\|$.

The wave variation is made in the column in reference §1. For
$|z|\le g$ internal ends and contractions have their common analytic
disk by reference §3. At a single flat insertion all arguments use
the original stencil. Every other varied kernel has a second small
factor, a nonconstant argument on its short guard or a cut gain.
Therefore the estimates of [Wave §2](../overlap_adjoint_20261205/overlap_occupied_wave_dec24.md) apply with the same
free stencil $\mathcal D$,

$$
 \|E'(0)\|_A\le C_A w(x)/L,\qquad
 \|E'(z)-E'(0)-z\mathcal D\|_A\le p g|z|.                            \tag{1}
$$

This is before the short normalizations. $E'$ denotes the full
regular family on this branch, including the result of integrating
nondefault fine fields.

## 2. The two fits and the scalar

Use $q_f=\pi/n_0$, $q_g=2\pi/n_0$. The fermionic readings are at
$\pm q_f(1,1,1,1)$ and the gauge reading at $q_ge_0$. On sides
$n_s=3^i n_0 L^s$ these lie in the proper meshes. The change of spin
in Hierarchy §3 has the same linear coefficient for $\mathcal D$,
by $\operatorname{Tr}T_0^\dagger T_\mu=\delta_{0\mu}/2$.
Fix the constants of Wave (2), (4) for this choice. On the circle
$r_z=32C_w C_A w(x)/(L h^2)$ the bound in (1) gives
$|z+W^\chi_{q_f}(E'(z))|\le3r_z/32$ after the original delays.
Hence there is a unique zero of the wave reading on the closed half
disk, by contraction with constant $3/16$. The holomorphic solution
has $h^2|z|+\|E'(z)\|_A\le C'_A w(x)/L$.
The short jet removed after the fit is bounded by
$2C_w h^{-2}e^{-A m_L}\|E'\|_A$, $m_L=\lceil L^{1/3}\rceil$.
The replacement on a cover of size $m_L$ thus has bounded cost
even at the increased cover exponent. Include its mask difference.

For each short scalar remove $c_i=f_i(1)$ by the identity
$\chi_i f_i=c_i+\chi_i(f_i-c_i)-(1-\chi_i)c_i$.
Use the affine clover subtraction of Reset §2. A Hessian on a pair of
unit curls costs $C(t')^{-2}$ in this norm. After aligning clovers,
let $d_{\rm loc}$ be their coefficient. Use the whole remaining
scalar family $E_1$ in
$d_q=-G_{q_g}(E_1)/G_{q_g}(S_{\rm cl})$. Reset (5) applies even to
winding terms. The lower bound on the unit response uses the
periodic curl square $2\sin^2(q_g/2)/q_g^2\ge2/\pi^2$.
The estimate on $d_q$ has the extra factor
$q_g+e^{-A_1m_L}$, so placing its short contributions on the longer
covers preserves the return estimate. Every restoration uses the
actual clipped action and its signed old-indicator correction.
Since $w(x)/(t')^2\le1/S_x$, the two shifts give
$|\Delta|=|d_{\rm loc}-d_q|\le C_{L,h}/S_x$.

Thus Reset (1) holds for this auxiliary choice. In particular one
can take $L$ and the delays so the two output norms are each at
most $w(x)/1000$. The fitted coupling is
$\beta'=\beta+u_g+u_f-\Delta$. Keep **one** scalar $u_s$ by
Reset (7), including the flat noise and Gram terms,
$\log\lambda_z(1,1)$ and the freshly removed short constants.
At the bare end restore the plaquette constant once. The estimate
$|u_s-u_{s+1}|\le C_{L,h}(1+\log y)n_s^4$ follows as in Reset §4.
It does not imply a cutoff-uniform bound on the sum of these scalars.

All the choices in these estimates are made for the designated tests
before varying a coupling. Truncated integrals in real variables
are holomorphic in the parameters. The absolute sums, the fixed
predicates and the uniform wave iteration give locally uniform
limits on the stated disks. Startup (1)–(2) and Spin Gaussian §6
give the initial arrays. At the next coarser step the threshold and
radius are exactly the previous output ones and $w$ decreases with
its argument. This proves the induction on every admissible trial.

## 3. Which parameters are intrinsic even off the solution

There is a useful check on this induction. At a given trial step
let $\widetilde H_s(U,z)$ be the full output **before** imposing the
trial coupling at $s$, and let $A_s$ pair it with the normalized
occupied ket at $H$. On a weak neighborhood the exceptional packing
is the unit. Pairing kills every nonempty relative excitation. Thus
$A_s$ is the exponential of the total scalar, including the scalar
part of the remaining regular logarithm. On this chart the fitted
coupling is exactly

$$
 \beta'_s=
 \frac{G_{q_g}(-\log A_s-S_{\rm loop}-I_s)}
      {G_{q_g}(S_{\rm cl})} .                                        \tag{2}
$$

At identity the projected opposite-type two-leg part divided by
$A_s$ is the wave reading's input. The stationary displacement
vanishes there. These are full readings, so (4) of reference
preserves them. This conclusion also holds on a sequence of
inconsistent local coupling trials **with the following convention**.
After finding the wave and $\beta'_s$, feed the next operation the
ket

$$
  \exp\{S_s(U;\beta'_s)-S_s(U;\beta_s)\}\,
       \widetilde H_s(U,z_s).                                       \tag{3}
$$

Both actions in (3) include the prescribed real masks. Formula (3)
is exactly keeping the calculated arrays and changing the coefficient
of the external action to the trial value. At the first step the
incoming ket is fixed. If two correct auxiliary evaluations have
the same incoming ket, the same column and trial law, their outputs
agree for every $z$ by reference (4). They yield the same wave on
the common uniqueness disk, the same (2), then the same (3).
Induction proves equality of these trial readings wherever both
representations are valid with the common conventions. No invalid
mixed inverse is invoked. Equation (2) does not identify either
the separate $u_s$ or a short marked matrix.

## 4. Uniform inversion

Write $x_j=x+j\ell$, $Z(x)=1+\log x$, $r_j=x_j/Z(x_j)^{30}$,
$c_s=x-\sum_{j<s}(u_{g,j}+u_{f,j})$. These stationary increments
use identity germs and are unchanged. For all
$|\beta_j-c_j|<3r_j$ the preceding induction defines holomorphic
$\Delta_j$ depending only on the finer variables, with
$|\Delta_j|\le d_j=C_{L,h}/S_{x_j}$. Delay until
$400 d_j Z(x_{j+1})^{32}\le\ell$. Then Trajectory (5) yields

$$
 4d_j\le r_{j+1}-r_j,\qquad
 \sum_{j\ge t} d_j/r_{j+1}\le1/(400 Z(x_t)).
$$

The trial map $c_s+\delta+\sum_{j<s}\Delta_j$ sends the closed
radii $r_j$ into themselves for $|\delta|<r_0/8$. A unit sup-norm
direction has Cauchy radius $r_{j+1}$ for $\Delta_j$ on those disks,
because only finer components enter. This gives the Lipschitz
constant $1/400$ with no factor of depth. At the unique solution
(3) has multiplier one. The change from shifting the target by
$\delta'-\delta$ differs from the constant vector of that shift
by at most $|\delta'-\delta|/399$ in maximum norm.
For $s+k\le N$, [Running (2)–(3)](../overlap_adjoint_20261205/overlap_occupied_running_dec24.md) and the signed
period comparison in Hierarchy §2 therefore give

$$
 \left|\beta_{s+k}-\beta_s-\frac{3}{\pi^2}k\log L\right|
 \le 2 C_g+Z_L+C_{L,h}\sum_{j=s}^{s+k-1} S_{x_j}^{-1}.
$$

The $2\pi^2$ conversion gives six. The last sum is bounded by
$k/S_{x_s}$, and by $4N/S_{x_N}$ on the full interval. The
summable sensitivity bound above is distinct from these interval
bounds. On this family $\beta_0=x+\delta$, the microscopic
coefficient is $\beta_N-2\kappa$ and the bare mass is zero.
The [marked calculation](columns.md) checks the additional
requirements of the fitted Ward calibration.
