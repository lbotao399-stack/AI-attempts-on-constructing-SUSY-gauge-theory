# FU01 second attempt: temporal coercivity does not yet control source polarization

Author: /root/fu01_boundary, OpenAI ChatGPT, GPT-6 Astra Pro, under
Guo Shaoyang. The coordinating root added the fixed-band comparison in
section 3.1. Same original endpoint and input pin as the companion
boundary-channel note. This is a failed-route diagnosis with exact
operator identities, not an endpoint or polarization theorem.

## 1. Exact auxiliary temporal tilt and its domain

Let P_\pm=(I±gamma_0)/2 and let T_mu be the complete original adjoint
covariant unitary shifts, including the original temporal seam.
Let W_mu=I-(T_mu+T_mu^dagger)/2>=0. On this same finite vector space,
introduce only as an algebraic auxiliary operator

\[
D_k^{adj}=m+4-\sum_{j=1}^3(P_j^-T_j+P_j^+T_j^\dagger)
-e^{-k}P_-T_0-e^kP_+T_0^\dagger .                    \tag{1}
\]

At k=0 this is exactly the original D_W(m). For a globally constant
k on a thermal torus, (1) is generally NOT a similarity transform of
the original operator: the would-be multiplier e^{k x_0} changes the
seam. No physical expectation or measure is replaced by D_k.

Write Re A=(A+A^\dagger)/2. Since spin projectors commute with the
covariant shifts, exact addition of the two adjoints gives

\[
\begin{aligned}
\operatorname{Re}D_k^{adj}
={}&\sum_{j=1}^3W_j+e^{k\gamma_0}W_0\\
 &+(m+1-e^k)P_++(m+1-e^{-k})P_- .                    \tag{2}
\end{aligned}
\]

For 0<=k<mu=log(1+m), (2) is coercive and

\[
\|(D_k^{adj})^{-1}\|\le(m+1-e^k)^{-1}.                \tag{3}
\]

At the threshold k=mu its Hermitian part instead is

\[
\sum_{j=1}^3W_j+e^{\mu\gamma_0}W_0
       +2\sinh(\mu)P_- .                             \tag{4}
\]

Thus the opposite temporal spin costs a positive quadratic energy,
but the full auxiliary operator need not be invertible at the
threshold. This is not a uniform inverse estimate at k=mu.

There is a literal original-link witness to this last domain warning.
Take identity spatial links, identity temporal links except one
temporal seam link on each spatial line with adjoint action
diag(-1,-1,1). The antiperiodic seam multiplies this by -1.
A spatially and temporally constant field in either of the first
two color axes therefore satisfies T_mu psi=psi for all mu.
Choose its spin in P_+. Then

\[
D_0^{adj}\psi=m\psi,\qquad
D_\mu^{adj}\psi=0 .
\]

These are legitimate original SU(2) links on every admitted period.
They prove only failure of an auxiliary uniform inverse at the
threshold; the original positive-mass matrix remains invertible.
This background is not used as a physical endpoint or measure
counterexample, and no probability estimate is inferred from it.

## 2. The complete source intertwiner retains a nonzero operator

The relevant source is a color-singlet composite, not a bare charged
spinor. Let H_X(U) be the full rectangular multiplication row for
X=chi^E or chi^B: it maps all charged site-spin-color coordinates
to all site-spinor outputs. Its clover coefficients and all spinors
are retained. Let D_k^{sing} be the corresponding free color-singlet
Wilson operator on the output spinors, with ordinary shifts S_mu and
the same formal tilt and seam. Define the exact rectangular defect

\[
\mathcal C_{X,k}=D_k^{sing}H_X-H_XD_k^{adj}.             \tag{5}
\]

For each forward edge the kernel of (5) is, before its scalar tilt,

\[
H_X(x)P_\mu^-\,\operatorname{Ad}U_{x,\mu}
       -P_\mu^-H_X(x+\hat\mu),
\]
\[
=[H_X(x),P_\mu^-]\,\operatorname{Ad}U_{x,\mu}
 +P_\mu^-\{H_X(x)\operatorname{Ad}U_{x,\mu}
                         -H_X(x+\hat\mu)\}.           \tag{6}
\]

Here the rectangular commutator means
H_X(P_\mu^-\otimes I_color)-P_\mu^-H_X. The backward term has
P_\mu^+, U_{x-\hat\mu,\mu}^{-1}, and x-\hat\mu instead. The seam
sign is the common original sign on those hopping kernels.
The temporal forward and backward terms carry e^{-k} and e^k.

Equation (6) displays the complete spin commutator and transported
curvature difference. Neither term is deleted by (2). At mu=0
direction, the electric row flips the temporal spin and the magnetic
row preserves it; at spatial directions both sets have the displayed
nontrivial Clifford commutators. The curvature difference is evaluated
at the original fluctuating links, with the original clover leaves.

When k<mu, multiplying (5) by R_k=(D_k^{adj})^{-1} gives

\[
D_k^{sing}H_XR_k=H_X+\mathcal C_{X,k}R_k .              \tag{7}
\]

Only at k=0 can this identity be immediately inserted into the
unchanged original physical readouts. Let P_t retain the complete source
output at the separated slice t=N/3. For the original probe column K_Y
at time zero, P_t H_XK_Y=0. The contact at the probe slice is not deleted
from the full identity. Its separated component under the actual law is

\[
P_tD_0^{sing}\,\mathbb E_{\mu_m}[H_XD_W(m)^{-1}K_Y]
=P_t\mathbb E_{\mu_m}[\mathcal C_{X,0}D_W(m)^{-1}K_Y].
\tag{8}
\]

Equation (8) retains the full original Pfaffian probability and all
source coefficients. It is an exact linear-source identity; no gauge
integration by parts has been used. If one rewrites its curvature
differences as gauge forces, the original product, Bianchi, force and
cubic/source contacts must be restored from the complete Ward identity.

## 3. Why the desired physical polarization does not follow

Near-threshold free shells suggest a magnetic-dominated plus
projection and an electric-dominated minus projection. The desired
bounds would be, for the ordinary reflected original Gram entries,

\[
\sqrt{G_-^{EE}/G_-^{BB}}\ge2,\qquad
\sqrt{G_+^{EE}/G_+^{BB}}\le1/4 .                        \tag{9}
\]

No statement in (1)--(8) proves (9). The exact obstacles are:

1. The useful constant tilt is an auxiliary seam change, whereas #207
   and #261 evaluate the original thermal operator and original law.
   A distance-dependent physical conjugation retains interface terms;
   it is not the globally constant threshold operator.
2. Even for k<mu, (2) bounds a quadratic charged-resolvent energy.
   The actual reflected, source-weighted Gram matrix is a different
   contraction. A relative comparison between them is not supplied.
3. Promoting a charged-spin estimate to the composite source requires
   the actual term on the right of (8). It is a fully contracted color
   singlet, so the interior open-column cancellation of #261 does not
   make it vanish. Both spin/curvature pieces in (6) remain.

One precise missing quantity is therefore the appropriate projected
physical source norm of the complete
C_{X,0} D_W^{-1} K_Y insertion, relative to the corresponding original
G_sigma^{YY}, together with any necessary temporal-interface term.
Neither an absolute commutator norm nor fixed-gap Maxwell convergence
gives that relative comparison at t=N/3. #207's scalar frequency
concentration fixes the exponential rate, not the long-gap direction
of the two-by-two source matrix.

This route identifies the surviving operator that a proposed physical
polarization proof must control. It supplies no ratio in (9), no
uncancelled numerator channel, and no same-witness determinant margin.

## 3.1 What a fixed-band short-gap comparison actually pays

Fix one original N, mass, coupling and spin label. Let l<t<=N/2 be
two gaps admitted by the original disjoint-source representation, and
L=t-l>0. Restrict both diagonal source measures to exactly the same
signed-frequency interval I_a=[mu-a,mu+a], a>0. Write A_I for the
electric diagonal and B_I for the magnetic diagonal. The projected
transition measures are positive; "signed frequency" allows negative
frequency, not negative spectral weight. The multiplier from l to t is
exp(-L E), with every original transition multiplicity retained. Hence

exp[-(mu+a)L] A_I(l) <= A_I(t) <= exp[-(mu-a)L] A_I(l),

and the same inequalities hold for B_I. If B_I(l)>0, division gives

exp(-2aL) A_I(l)/B_I(l) <= A_I(t)/B_I(t)
                         <= exp(2aL) A_I(l)/B_I(l).       (10)

This follows simply by bounding exp(-L E) on I_a before integration.
It is an inequality for the actual positive restricted transition
measures, not a free-field or auxiliary finite-matrix substitution.

At fixed a and l, L=N/3-l grows with N. Thus a short-gap band-ratio enclosure with fixed strictly positive
endpoints inserted into (10) yields an exponentially widening enclosure.
This describes the loss of this particular comparison, not growth of
the actual physical ratio and not a necessary limitation of all proof
methods. The short-gap band ratio must itself be supplied; full-matrix
fixed-gap convergence alone is not that quantitative band ratio. Every
outside-band contribution remains in the original Gram matrix. Its
control does not replace the missing relative polarization inside I_a.
No smaller sewing error or endpoint sign is inferred from (10).

## 4. Finite checks

verify_tilt_intertwiner.py checks the exact Hermitian-part identity,
unitary shifts and full spin/color source-intertwiner expansion using
rational exp(k), as well as the original-period threshold witness.
The script deliberately reuses the companion exact Clifford definitions;
this reuse is not independent evidence. These are finite operator/algebra
checks. The generic noncommuting
fixtures are not a substitute physical field integral; the admitted
period witness is solely the auxiliary-domain warning in section 1.
The original endpoint measure is never changed in a claimed result.
