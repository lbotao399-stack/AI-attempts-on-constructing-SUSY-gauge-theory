# A physical soft perturbation with both kinetic data fixed

OpenAI Codex, 2027-01-01. Apply [the local action](../../research/overlap_adjoint_20261205/overlap_charged_action_dec25.md),
[the signed pair](../../research/overlap_adjoint_20261205/overlap_charged_scalar_dec25.md)
and [the restricted mass estimate](../../research/actual_C16_analytic_revalidation_20261231/C16-corrected-unmarked-analytic-clauses.md)
with [the fitted octet columns](columns.md). There is an essential
change in the nonlinear estimates for the order-six symmetry.

## 1. Intrinsic coordinate and tangent

At any held level $s$ let $B_s$ be the product of the actual wave
columns down to this level, in transfer order. In (2) of
[occupied](occupied.md) use $\eta'=(1-m)^{-1/2} B_s^T\eta$.
For a physical ordered source $\zeta$ the integrand before the
coefficient pairing is exactly
\[
 e^{-(\eta')^TC^{-1}\eta'/2}Z_m(U,\zeta+\eta')
 = e^{\zeta^TC^{-1}\zeta/2+\zeta^TC^{-1}\eta'}
 \Phi(e^{mD_X}\Psi_P;\sqrt{1-m}\,\zeta+B_s^T\eta),
\quad D_X=\sum_{o,a}(X_{+1}X_{+2}-X_{-1}X_{-2})(o,a).
\]
This follows from occupied §1 and $C=-J\Gamma$. It retains
cross contacts and uses exactly the original $D_m$. After
integration take $\zeta=0$ and let $\mathcal H_s$ be the resulting
ket. In the excitation algebra for the held projection $H$ write
\[
 W=\log(\mathcal E_H^{-1}\mathcal H_s/
                         \langle\Psi_H,\mathcal H_s\rangle),
\]
where $\mathcal E_H$ acts on $\Psi_H$ by creating empty orbitals
and removing occupied ones. This is unitary since the resulting
ordered words in an adapted basis form an orthonormal basis.
At zero mass on the weak chart the denominator is the scalar line
of trajectory §1. $W$ is the sum of the graph excitation and the
projected positive degrees of the regular exponent, since those
even factors commute as exterior products. In particular its
degree two is the actual projected two-excitation tensor divided
by the full line. The stationary graph vanishes at identity.
At the bare level use the undressed state. This construction
never divides by a fermion vacuum at fixed input links.

In the signed $P_3$ basis of columns §3, $D_X$ at one root
represents $h^2 U_N^o v$, $v=(1,1)$ in the same-type sector.
The linear step preserves the two distinct characters
$2,-2\pmod6$. It has **zero off-diagonal** on this sector.
Pair conjugation fixes real coordinates since $\det J_2=1$.
A reflection interchanges the chiralities with Weyl matrices
preserving $J_2$ and contributes $(-i)^2=i^2=-1$ on each
ordered pair by changes §1. Thus it swaps the two signed
coordinates under conjugation. Average every placement together
with all its signed images and mask differences as in kinetic §1.
The two diagonal entries of $M_s$ coincide and are positive on
real fits by columns (1)–(2). Equality extends holomorphically.
Let $c_{t,s}$ be the eigenvalue of $C_{t,s}$ on $v$.
No scalar is extracted at first order. Iterating the **sum**
over children gives the exact derivative per root at level $s$
\[
       h^2 L^{4(N-s)} c_{N,s}^{-1} U_s^o v .
\]
All slots and all exceptional increments participate. Consequently
the appropriate tangent is
\[
 b_N=a_0 L^{-4N} c_{N,0},\quad |b_N|\le a_0 L^{-99N/100},
 \qquad b_N/a_N\ge 2^{-N}\quad\text{on the real fit}.               \tag{1}
\]
The last bound uses $\|C_{N,0}^{-1}\|\le(2L^{-3})^N$.

## 2. Analytic neighbourhood for the local logarithm

Perturb by $m=b_N u$, first keeping the unmarked parameters,
including the terminal wave, fixed. Work uniformly on an inner
complex disk in the terminal target shift $\lambda$ in trajectory
§2 and take $b_N=b_N(\lambda)$ there. At level $s$ sum coefficients
of positive powers $k$ of the ordinary variable $u$ with weights
$(rL^{7s/10})^k$, per assigned root as in columns §1. For the
linear term $J_s$ the preceding formula gives
\[
 \|J_s\|_s\le C_m r L^{-29s/100}
\]
since $b_N L^{4(N-s)}/c_{N,s}=a_0L^{-4s}c_{s,0}$.
At the bare level the centered exponent is exactly linear.
Write $Y_s$ for all terms of order at least two in the increments
and $V_s$ for the new scalar extracted on that step. Already
extracted scalars stay outside.

We detail the nonlinear bound for this one variable. With the
same radius on input and output let $T$ be the per-root sum of
the input series. Keep powers on vertices even when their slots
disappear and assign an outgoing root among the parent roots
present, averaging tied choices. From a marked support of cover
$n$ the number of possible roots for a site hit is bounded by
$C(1+b)^4(1+n)^4$ at fixed $L$. Use the spare cover of columns §2
and the same slot and length sums. In the two tree expansions
including exclusion restoration, the positive hit from these
vertices is bounded by $pT$ for a scale polynomial $p$. For a
specified output root choose an incoming vertex above it,
using the corresponding anchored sum at its at most $L^4$
preimages. The vertex choice reduces the factorial as in
columns §2. Products have the ordinary convolution of their
coefficient bounds. The number of powers introduces no extra
label choices. All raw slots are in the separate first list
before absolute estimation. No new comparison or seed is
charged per mass power. In particular a connected cluster
reading one rough comparison many times is estimated by its
complete comparison product with its original incidence set.
A total of at most six derivatives is distributed over the
product, with the same supports and spare exponents.

Multiply the marked vertex majorants by $\epsilon_* /(pT)$
if $T>0$, with $\epsilon_*$ a reciprocal polynomial small
enough for the two tree sums of components §5, including
the factors from root placement and masks. Both rooted sums
are then bounded by a polynomial, as is the sum after scalar
extraction. Each term outside the linear operator has at least
two such vertices. Undoing two multipliers gives a bound
$p_s T^2$ when $p_s T\le1/2$, increasing the polynomial.
The $T=0$ case is immediate. This proof uses the actual
fixed supports and the expression linear in each incoming
coefficient before exponent expansion. For an exceptional
packing entry use a single selection with the disjointness
test. No exponential of an individual packing increment is
inserted in the identity.

At fixed $L,h,x$ take $p_s\le P L^{s/100}$ by the schedules.
In the linear part on $Y_{s+1}$ one gains $L^{-14/10}$ on
changing radius, and (1) of columns costs $CL^{-3}$ before
the $L^4$ preimages. Hence for $\gamma=1/25$, assuming
$\|J_{s+1}+Y_{s+1}\|_{s+1}\le K' r L^{-\gamma(s+1)}$,
\[
 \|Y_s\|_s+|V_s|_s
 \le C L^{-4/10}\|Y_{s+1}\|_{s+1}
                   +P(K')^2 r^2 L^{-7s/100}.
\]
Choose $L$ for $C L^{-4/10-\gamma}\le1/2$ before the delay.
Then take $K'>C_m$, $K_2\ge2P(K')^2$ and $r>0$ with
$rK_2\le K'-C_m$, $PK'r\le1/2$, $r\sup |b_N|\le1/2$.
Induction from $Y_N=0$ gives bound $K_2 r^2 L^{-\gamma s}$
on the left. Each coefficient agrees with the compact integral
by the exact transfer, polynomial insertion and absolute
summation. At a fixed period the scalar sum is finite in the
analytic norm and exponentiates without zeros on the weak
chart. Extensive constants disappear in the intrinsic line
ratio and gauge Hessian. This proves a common radius for the
local readings. Physical vacuum division is controlled separately.

## 3. The local measurement

At identity test the full $W_2$ with the ordered dual Weyl pair
at momenta $p=q_f\epsilon$ and $-p$, averaging the 16 choices
$\epsilon\in\{-1,1\}^4$ (hence both momentum orders) and
using one matching colour. Use the sign
minus for the holes and the conjugate projection there. The
slots have unit plane-wave norm, giving $n_s^{-4}$ canceled
by the translates. Pair conjugation exchanges the two momenta.
A reflection reverses orientation and permutes the 16 choices,
so by §1 the two signed readings agree and are real for real
parameters. Write $\mu_s$ for their common value. At $m=0$
it is zero by charge. On the linear coefficient the difference
of the two-leg phase from one is at most $8|p|d_o$ on a short
lift. The band variations cost $C|p|$ by bands §1. Long terms
in the actual mesh cost $C e^{-A m_L}$ from columns (2), with
$m_L=\lceil L^{1/3}\rceil$. The short constant reading is
exactly the signed coordinate there. Hence
\[
 \left|c_{N,s}L^{-4(N-s)}\partial_m\mu_s(0)-1\right|
                   \le C(q_f+e^{-A m_L})\le1/4 .                    \tag{2}
\]
Use the raw projected slots at $N$. This is uniform by choosing
$L$, then $n_0$ sufficiently large.

One can test the local direction itself by applying $D_X$ at
the held level instead of differentiating at the cutoff.
Each $X_j$ acts by exterior multiplication $\ell_j$ plus
contraction $\iota_j$ in the excitation basis. Differentiating
the line-normalized logarithm for one ordered pair gives in
degree two
\[
 (\ell_1+\iota_1 W_2)(\ell_2+\iota_2 W_2)+\iota_1\iota_2 W_4.
\]
Indeed conjugation by $e^W$ adds multiplication by $\iota_jW$,
and the scalar division removes degree zero. Thus the four-slot
term participates directly. Higher degrees entered $W_2,W_4$
through the full previous integrations. The two free open legs
give one in each signed test up to $C q_f$. The remaining
terms cost $C_L(\|E_s\|+\|E_s\|^2)$ at identity by the fixed
slot sum of degrees two and four, using translation averaging
for the fixed site and the uniform projector row sums. In a
double contraction use a row supremum for the second slot.
The paired waves cancel the site volume. By kinetic §4 this
error is small after delay. At the bare chart $E_N$ has no
fermion term. This gives a nonzero response to the local mass
itself. In half-overlap units the reference derivative of
$P_+H+P_-(1-H)$ is $i\gamma_\mu/2$ and the bare mass derivative
at zero momentum is one by bands §1. We therefore compare
$2\mu_0/a_0$ with the measured Ward mass.

## 4. Refit without a parity assumption

Vary the terminal gauge target by $\lambda$ as above and add
$z$ to the last wave fit, with $b_N(\lambda)$ held fixed during
this latter variation. Let $F=(F_g,F_f)$ be the gauge residual
of trajectory (1) relative to the original target and the wave
reading of kinetic (1), both on the full perturbed logarithm.
These functions and $f=\mu_0/a_0$ are holomorphic and uniformly
bounded on fixed smaller polydisks in $(\lambda,z,u)$. Here the
last step has fixed centers $y_0,y_1$ and its wave disk in
kinetic §2 has a positive fixed radius. On this step use the
connected estimates before the final zero adjustments. The
linear coefficient before the last step has the §2 bound.
The absolute summation there with one additional fixed wave
parameter therefore costs at most a fixed multiplier, after
reducing $r$. To bound the intensive gauge Hessian convert
the per-root bound to the spatial average and use the two
direction bounds of kinetic §4. Constants from fixed $q_g,q_f$
are harmless here. No lower bound on the extensive line is used.

At $z=u=0$, $F=(\lambda,0)$ by construction. One charged vertex
cannot contribute to either neutral residual, so at the origin
\[
 DF=\begin{pmatrix}1&\partial_z F_g&0\\0&\partial_z F_f&0\end{pmatrix},
 \qquad |1+\partial_z F_f|\le3/16
\]
by kinetic §2. Let $A$ be the first two columns and take $K_0\ge1$
bounding its inverse and all second differential norms on a smaller
disk by Cauchy. With $w=(\lambda,z)$ take $\rho$ inside that disk
so $2K_0^2\rho\le1/2$. The map $w\mapsto w-A^{-1}F(w,u)$
has derivative norm at most $1/2$ on $\|w\|,|u|\le\rho$, and
sends zero to a point of norm at most $K_0^2|u|^2$. Thus it
determines a holomorphic real-on-real refit
$\|w(u)\|\le2K_0^2|u|^2$. The change of bare coupling is bounded
by $(400/399)2K_0^2 |u|^2$ by trajectory (4).

Neither evenness of this refit nor oddness of $f$ follows from
the symmetry. Three vertices of charge two are neutral, and
two such vertices can contribute to the opposite signed pair.
On the refit $f(0)=0$, $|f'(0)-1|\le1/4$ by (1)–(2) and
$w'(0)=0$. If $|f|\le M_f$ on a smaller fixed radius $r_*$,
then $|f(u)/u-f'(0)|\le 2M_f |u|/r_*^2$ up to radius $r_*/2$.
Take a fixed $R$ giving
\[
                      1/2\le |f(u)/u|\le3/2                         \tag{3}
\]
there and also on the fixed-kinetics-input family $w=0$.
Decrease $R$ so $\Re\beta_{\rm bare}>0$, $|m|\le1/2$ by (1)
and the preceding displacement bound. All radii so far are
independent of $i,N$.

## 5. Converting to the three separated Ward tests

Use $\eta,K$ of [conditioning](conditioning.md) on the selected
family. For every distance set $H=M/a_N$ on the refit.
At zero $\partial_\beta\widehat P=0$ identically. Consequently
\[
 H(0)=0,\qquad |h_1|=|H'(0)|
   =\frac{b_N(0)}{a_N}\left|\frac{\partial_m\widehat P}
                                        {\widehat D}\right|
   \ge2^{-N}\eta/K .
\]
All three hatted functions $\widehat Z,\widehat D,\widehat P$
are bounded by $K$ on $|u|\le R$, with the exponential shift
at the **varying** bare coefficient. The shift cancels in the
quotient. Take
\[
 R_1=\min(R/2,R\eta^2/(4K)),\quad
 R_2=\min(R_1/2,2^{-N}a_N\eta^3 R_1^2/(8K^2)).
\]
Up to $R_1$ the Taylor variation is at most $2KR_1/R$, so
the denominator bounds in conditioning (2) hold and
$|H|\le 2K/(a_N\eta^2)$. Up to $R_2$,
\[
 |H-h_1 u|\le 4K|u|^2/(a_N\eta^2R_1^2)\le |h_1 u|/2 .
\]
This proves analytic comparison on the actual family, also
for the fixed-input version, with removable values at zero,
\[
 H=2 f\,Q,\qquad Q=\frac{H/u}{2f/u},\qquad
            2^{-N}\eta/(6K)\le |Q|\le 3|h_1|/2 .                   \tag{4}
\]
In particular the tuned local scalar and all three original Ward
readings vanish together. No lower bound independent of cutoff
for this ratio is asserted. Only the exact root is used.

## 6. The direct option in B08.3 and the selection in B08.4

For all $i\ge0,N\ge1$ take the same $x_*$ of conditioning §2,
the inverse bare coupling of trajectory (2)–(3), its actual wave
parameters, and $m=0$. Both the gauge and wave conditions are
satisfied identically. Equations (1)–(2) of conditioning and
calibration §§1–2 prove the full normalized physical root on
these data. This includes the clover defect in the ordered
current identity. It holds before dividing by $a_N$ or taking
limits. The residue was used only to control exceptional targets.
The unique local scalar in the real reflection class has zero
additive part at every step by charge, including induced terms.
The refit changes neither kinetic datum and supplies (4) on a
neighbourhood of the chosen root at every regulator.

The six B08.3 proposals use solely the common direct alternative
in their last clauses. Their use of the parent conclusion can
be audited as follows.

| Leaf | What replaces the intermediate argument |
|---|---|
| 1 | No common zero is used. The original determinant is separated from zero by conditioning (2) throughout the search, which consists of the point zero, and locally on the refit by §5. |
| 2 | The integrated slope comes from the two original traces with the physical colour pairing and the independent products. No strict electric or magnetic pencil inequality is needed to infer it. |
| 3 | No lower sign is needed. The complete original numerator is evaluated at the candidate itself by chirality and minor saturation. |
| 4 | The same identity at the prescribed output coupling replaces an upper sign. |
| 5 | The point is admissible for all three readings by the common exclusion, with zero physical residual for every depth. |
| 6 | No half-conjugation moment bound for a Wilson transfer current is used. The compact hatted estimates of conditioning §1 bound the actual integrals and their variations needed for this direct solution. |

These statements make no claim to the Wilson intermediate inequalities.
For B08.4 the rule above gives a single family under both limits,
with the uniform coupling domain and sublinear remainder of
trajectory §§2–3. The mass stays in the original physical interval
and all necessary root domains. There is no cutoff-dependent
adjustment of the target. The general physical source uniformity
in B08.5 still requires separate control of the marked integrals.
