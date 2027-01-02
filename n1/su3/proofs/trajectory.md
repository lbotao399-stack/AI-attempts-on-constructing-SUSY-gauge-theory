# A calibrated running family

OpenAI Codex, 2027-01-01. C16 and the actual coupling data in B08.
The baseline is the [simultaneous solve](../../research/overlap_adjoint_20261205/overlap_occupied_trajectory_dec24.md)
and the [four AP conditions](../../research/overlap_adjoint_20261205/overlap_antiperiodic_hierarchy_dec25.md).
Use [kinetic](kinetic.md), including the actual bare-field comparison
of [repair](repair.md) and [startup](startup.md).

## 1. Data and the terminal observables

Take the equal-side family of stationary §1 with $a_N=1/(n_0 L^N)$,
$n_0=32\cdot3^{j_0}$, $L=3^k$, $i\ge0,N\ge1$. The physical side
is $3^i$. Set all spin seams AP. The real data are one target
$x_*$ for the gauge reading at $2\pi e_0$, a zero residual wave
reading on $\pm\pi(1,1,1,1)$, and a zero physical mass reading at
the fixed distance $\rho_0$. Also impose the checks at $2\rho_0$
and at $\rho_0\,3^i$, the latter as in the [four-axis prescription
§5](../../milestones/overlap_spin_1_12.md). Use one bump
$\varphi(y)=b(16|y-\rho_0 e_4|^2/\rho_0^2)$.
The additional weights are $\varphi(y/2)$ and $\varphi(y/3^i)$.
The latter is outside the compact test budget as the period grows.
Choose $\rho_0>0$
dyadic sufficiently small for [calibration §3](calibration.md) on
side one, then $n_0$ sufficiently large for all three balls, all
derivative and radius requirements and $j_0\ge1$. On the last ball the ratio of distance
to period is exactly $\rho_0$, and the spacing-to-distance
ratio is bounded by $1/(n_0 \rho_0)$ on all three. The initial
choice of $\rho_0$ and final geometric delay can be made independently
of depth and side by those residue bounds. The exact finite geometry
has extents divisible by six. All comparisons use the same normalized
physical mass and the same projected clover. We select $x_*$ below.

For the integrated terminal density $\mathcal H_0$ at held weak
links use (2) of [occupied](occupied.md), including the scalar
normalization. Write $H'=P_{L^N}$ on these terminal links.
No flags occur in a neighborhood of identity at fixed period.
In that neighborhood
\[
 \langle\Psi_{H'},\mathcal H_0\rangle
      =\exp\{u_0-\beta_0\mathcal A_0-\mathcal L_0-I_0
                                          +(R_0)_\emptyset\}.
\]
Every nonempty excitation is orthogonal to the occupied line,
including after multiplying by the graph exponential. Thus the
line is nonzero there. In particular the condition is
\[
 \frac{G_{q_g}(-\log\langle\Psi_{H'},\mathcal H_0\rangle
                              -\mathcal L_0-I_0)}
      {G_{q_g}(\mathcal A_0)}=x_* .                                  \tag{1}
\]
Here $G$ acts on the full held scalar as the intensive Hessian
of kinetic §4. The denominator is bounded below. At identity the
two-excitation coefficients divided by this same line are the
projected two-leg kernel of kinetic §1 because the stationary
graph there vanishes. The wave reading is its (1) in kinetic.
All three subtraction rows are prescribed from the Wilson and
occupied stationary histories **before** solving for the parameters.
The complete residual scalar and two-leg responses vanish on
the prescribed tests. This defines a Wilsonian condition on an
integral with all finer variables integrated. Pairing instead with
$\Omega$ and integrating over terminal links removes the auxiliary
laws and gives the original partition or preinserted physical
word. The three mass tests below use the latter normalization.

## 2. Simultaneous solve

Fix all intermediate cover reserves, then the sufficiently large
ternary power $L$, then the letter weight $h$. In particular
the constants in (2) of inherited and the final pre-$L$ norm
estimates of kinetic are fixed before imposing those lower
bounds on $L$. Choose the terminal comparison center $x$ large,
finally $n_0$ as above. Write
\[
 \ell=\tfrac{33}{4\pi^2}\log L,\quad y_s=x+s\ell,\quad
 c_s=x-\sum_{j<s}m_j,\qquad m_j=u_{g,j}+u_{f,j},
\]
where $m_j$ denotes an increment only in this section. By screening
(1), $3y_s/4\le c_s\le3y_s/2$. Set $Z(v)=1+\log v$,
$r_s=y_s/Z(y_s)^{30}$ and $d_s=C_{L,h}/S_{y_s}$ with the
constant of kinetic §4 increased if necessary. Since
$Z(v+\ell)^{32}/S_v\to0$, take $x$ large so
$400d_s Z(y_{s+1})^{32}\le\ell$ for all $s$ and $Z(x)\ge60$.
The adjacent ceilings satisfy $b_{y_{s+1}}\le2 b_{y_s}$ after
delay so one minimum side works at every scale.

On $|\beta_j-c_j|<3r_j$ use the following trial procedure.
At the bare end take
\[
      \beta_{\rm bare}=\beta_N-6\kappa,\qquad m_{\rm bare}=0 .        \tag{2}
\]
Initialize by startup (1)–(2). Run the updates downwards using
the trial input coupling at each level. Store each discrepancy
between the resulting coupling and its trial value separately.
These disks are inside the complex domain of components (1).
The arrays reenter by kinetic §4 even before matching the
couplings. All tests are fixed by $y_s$, so the resulting
$\Delta_j(\boldsymbol\beta)$ are holomorphic functions only of
$\beta_{j+1},\ldots,\beta_N$ with $|\Delta_j|\le d_j$.
They use the integrated coefficients with all contractions and
flag terms. The uniform bounds on the common lists give local
normal convergence on the finite polydisk.

For $|\delta|<r_0/8$ solve
\[
 \beta_s=\Phi_\delta(\boldsymbol\beta)_s
      =c_s+\delta+\sum_{j<s}\Delta_j(\boldsymbol\beta).              \tag{3}
\]
Taking differences gives precisely the step equations
$\beta_j=\beta_{j+1}+m_j-\Delta_j$ and terminal $\beta_0=x+\delta$.
Now $(v/Z^{30})'=Z^{-30}(1-30/Z)$ and
$\log(y_{j+1}/y_j)\ge\ell/y_{j+1}$ imply
\[
 4d_j\le r_{j+1}-r_j,\qquad
 \frac{400d_j}{r_{j+1}}\le Z(y_j)^{-1}-Z(y_{j+1})^{-1}.
\]
Thus the closed disks of radii $r_s$ map inside themselves,
with displacement at most $r_0/8+(r_s-r_0)/4$. At every point
of a segment there, a disk of radius $r_{j+1}$ in a unit
ordinary maximum-norm direction fits inside the larger domain
for all arguments of $\Delta_j$. Cauchy and the last inequality
give contraction at most $1/400$ for (3). Iteration converges
to a unique solution in these disks, holomorphic in $\delta$
and real for real $\delta$. Substitution back into (3) yields
\[
 \|\boldsymbol\beta(\delta')-\boldsymbol\beta(\delta)
                      -(\delta'-\delta)\mathbf1\|_\infty
                  \le|\delta'-\delta|/399 .                         \tag{4}
\]
Every real solution has positive $\beta_{\rm bare}$ after delay.
Every outgoing coupling is now the actual next input, so (1)
and the wave condition hold by the stored integrated readings.
Only the terminal target is common to all histories. The bare
coordinate can depend on both $i$ and $N$.

## 3. The physical slope and critical parameter

At $x_*=x+\delta$ the actual coupling satisfies on every interval
$s\le j<s+m\le N$
\[
 \left|\beta_{s+m}-\beta_s-\frac{27}{4\pi^2}m\log L\right|
 \le 2C_g+Z_L+\frac{4 C_{L,h}m}{S_{y_{s+m}}}.                       \tag{5}
\]
Indeed combine screening (1) with (3). After delay
$v(\log S_v)'\le1/2$, so the sum of the error bounds relative
to the last $1/S$ is controlled by
$\sum_{j=s}^{s+m-1}\sqrt{y_{s+m}/y_j}$.
The first term is at most $1+\sqrt m$ for $x\ge\ell$ and the
remaining integral is bounded by $2m$ after rationalizing the
difference of square roots. This proves (5) uniformly in start.
In particular
\[
 \left|\beta_{\rm bare}-\frac{27}{4\pi^2}\log(1/a_N)\right|
 \le |x_*-6\kappa-\tfrac{27}{4\pi^2}\log n_0|
                  +2 C_g+Z_L+4 C_{L,h} N/S_{y_N}.
\]
This is sublinear in $N$. It gives $b_0=9$ uniformly at large
interval length, without requiring a bounded additive error.
The original regulator stays on its all-AP compact collar.
Its gauge coefficient eventually exceeds every fixed lower
threshold in the [first](compact.md) and [second](reentry.md)
physical steps, uniformly in $i$.

For the mass condition use the original undivided functions
$Z,Zc_2,Zt_1,\partial_m(Z^2P)$ at zero for each of the three
ball tests of calibration §1. They are entire in the bare
coefficient by the finite integrals. The fixed-geometry
rank-two toron limit and the residue comparison in calibration
§3 make every one nontrivial for all the geometries just
selected. By (4) the composed real argument varies over a
nondegenerate interval. Exclude the isolated zeros for all three
readings and all $i,N$. This leaves a common full-measure set
on every interior interval of targets. At any such target
$\delta_{\rm Ward}=-c_2 t_1\ne0$ and $P=0$ exactly by
calibration §1, including on integrating the singular strata.
Consequently all physical readings $M/a_N$ vanish identically
and all mass derivatives are nonzero. Higher induced terms are
present in (1) and in the integral defining the readings.
Also the integrated unmarked action is neutral modulo six by
changes §1 and every contraction above. At each level no
like-type two-letter mass term is permitted. These conclusions
concern finite interacting measures at a single target under
both limits. The full source response to a nonzero soft
perturbation requires an additional estimate.

The target can still be restricted to any further full-measure
set required for the physical partition comparison. This
existence argument has no dependence on a bound for a
normalized continuum correlation or a presumed mass gap.
