# Physical gluino transformation and first complete balance

OpenAI Codex, 2027-01-01. E07.1 and E12.1. Compare
[gluino shift](../../research/overlap_adjoint_20261205/overlap_local_variation_dec23.md)
and [ordered hard-cutoff identity](../../research/overlap_adjoint_20261205/overlap_local_ward_dec23.md).
Use the original sequence, measure, joint test and paths of
[breakings](breakings.md) and all slots of [products](products.md).
All profiles are smooth on compact physical lifts with the stated
AP continuation. The physical odd derivation is
$q_\xi=a^{-1/2}Q_\xi$ of [ward §4](ward.md), using a commuting
spinor and left odd variation.

## 1. The actual field shift

For the gluino part $q^\lambda_\xi$ alone the contact on a chosen
ordinary row is replacement by $2a^2\sum_p R_x Y_p(x)\gamma^p\xi(ax)$
with the original spin projection. At an undecorated invariant
vertex of $q$ slots, replace the chosen slot by
$2\sum_p Y_p^a(x)\gamma^p\xi(ax)$ in its colour position and
use weight $a^{4-3(q-1)/2-2}$ on the new vertex. In both cases
multiply by the sign of passing **all** preceding odd slots,
including equations. Then use the complete contact in products
§4 on the shortened list. This is the distributional limit
with uniform $o(1)$ on the joint test ball of breakings (2)
including the spinor profile. It requires $k=Q-1$ for a
nonzero reading. Every remaining mixed entry is $-C^{-1}$ in
equation-first order. The prescription depends only on labels
and hence applies with arbitrary elementary and local spectators.

Indeed the weights follow by subtracting $1/2$ from the
original exponents. The skew polynomial and paths are fixed
under the shift. Only partial matchings avoiding the varied
slot contribute. Moving a selected pair across that slot
changes its removal sign by the same parity as the change
of the shift sign when one of the pair preceded it. Thus the
remaining signs are exactly those above. Count $z$ in the
field-component degree before or after the replacement. A
changed singlet still counts once, while a changed ordinary
slot has no incident edge in these terms. Thus the operators
in products (4) agree. The true profile factor at its actual
site is outside the test jets. Moving it inside changes
nothing on complete assignments. On the remaining components
both estimates of products (5) gain one power by the derivative
product bound. The same estimate works if the profile is part
of a general joint test, by taking separate derivatives in
its argument before identification.

Write $O$ for the corrected ordered insertion including $h$.
With undecorated local singlets and all elementary rows, the
sum of these shifts also equals exactly
\[
 \langle (q^\lambda_\xi S_{\rm total})O\rangle
       -\langle q^\lambda_\xi|_{\rm eq} O\rangle .
\]
This follows by the constant Berezin shift. The first inserted
coefficient is $2a^{-1/2}\sum_x\xi_x^TC(G_x^a/g)
(D_m\lambda)_x^a$. An equation variation in the second gives
$2a R_v[D_m((G/g)\xi)]_v$, with every hopping term and
the original slot sign. Its equation correction is fixed
under this shift.

For example use an equation, $a\lambda^TC\Gamma\lambda/2$
and a curvature in plane $p$ of the same colour as the
equation. Take terminal test one. The intrinsic variation
of the bilinear is $-2a^{1/2}\xi^TC(G/g)\Gamma\lambda$,
since the two skew contributions agree and $G^TC=-CG$.
The internal Wick term is fixed. The preceding equation and
its mixed contact each give a minus. Multiplying its spin
index $\alpha$ by $C_{\delta\alpha}$ gives the limit
\[
             -2\kappa\int(\xi^TC\gamma^p\Gamma)_\delta
                                 \Phi(X,X,X)\,d^4X .                \tag{1}
\]
The matrix is invertible and the clover variance positive,
so suitable real bumps and a constant spin direction on
their supports give a nonzero answer.

## 2. Complete first identity

Let $H_{B|O},H_{S|O}$ append the original $a^{-1/2}B/g$
or $a^{1/2}S_\mu/g$ after the spectators with only their
previous corrections. Let $H_B,H_S$ also include corrections
involving the new field in breakings (4) and products (4)
respectively. Put $\Delta_B=H_{B|O}-H_B$ and
$\Delta_S=H_{S|O}-H_S$. Explicitly these differences are
minus the sum of terms whose pairing touches the appended
field. For a breaking the position marks in a subset require
an actual incident edge. With no such edge the subset operators
are exactly those of $O$. Every term is given at finite
spacing, including signs and all its original paths. Their
locality relative to those paths is breakings §4. Write
the row multiplying the appended spinor in brackets and
sum the Euclidean direction. Then
\[
\begin{split}
 (-1)^{k+Q}\langle q_\xi O\rangle
 -\Delta_B[\xi^TC]+\Delta_S[(\partial^c_\mu\xi/a)^TC]
 &=H_B[\xi^TC]-H_S[(\partial^c_\mu\xi/a)^TC]\\
 &=-\mathcal J_{O+S}[(\partial_\mu\xi)^TC]+o(1).                    \tag{2}
\end{split}
\]
Here $\mathcal J$ is products §4, including the Haar integral
of $h$. The first equality follows at the original spacing
by divergence-free substitution in ward §4 and summation by
parts. Each contraction preserves parity. Moving the odd
insertion past the spectators gives $(-1)^{k+Q}$, and
$1/(g\sqrt a)$ times the centered derivative of the current
produces exactly its physical row times the physical
derivative of the profile with the indicated minus.

In detail vary the entire spectator word by the signed
Leibniz rule. Write $v$ for the coefficient in ward §4.
Every link matrix varies by $a^{-1/2}v^a T_a U$, every
inverse by $-U^{-1}(q_\xi U)U^{-1}$. On all paths and
terminal products sum over each occurrence in order, using
the ordinary chain rule for $h$. This includes the sign
$(-1)^{k+Q}$ when $h$ is last. For clovers differentiate
all four leaves and their adjoints and apply $\Pi_0$.
Every row $A\lambda$ contributes both $(q_\xi A)\lambda$
and $A q_\xi\lambda$. For a stack $F D_m$ the change of the
negative source quadratic uses the same multiplier $-1/2$
and varies its matrix by
\[
 (q_\xi F)D_m C^{-1}F^T+F(q_\xi D_m)C^{-1}F^T+
 F D_m C^{-1}(q_\xi F)^T .
\]
The exterior source signs are those of left variation of the
whole exponential. Here $q_\xi D_m=a^{-1/2}\sum v_e^a X_{e,a}D_m$
with the full sign response. In products (2) use the actual
finite polynomial instead in each occurrence there, with
$q_\xi(1-QQ^*)=-(q_\xi Q)Q^*-Q(q_\xi Q^*)$, differentiating
the adjoint as a real-link function. Vary each factor of
each power, then take the skew part. All test jets have
fixed arguments under the field variation. These formulas
specify the variation of every contact polynomial in $O$.

By breakings (2) the first term on the right of the exact
identity vanishes in the indicated distribution norm. The
current term uses products §4 with an extra slot, so only
$k=Q+1$ can give a nonzero limit there. In particular (1)
is balanced by the remaining variations and contacts for
its $k=1,Q=2$. For a general joint test take the extra
spinor coordinate independently, applying the variation
and the centered difference there before any identifications.
Linearity at each tuple gives the same identity since the
spectator jets hold this argument fixed. The centered physical
difference costs one derivative and differs from the partial
derivative by $O(a^2)$ times three more. Use the norm of
breakings (2) plus three with the extra argument counted.
The combined estimate uses only $\|h\|_\infty$. For
differentiating $h$ use smooth functions, extending the
combination by the right side to bounded Borel observations.

For elementary spectators alone one may also keep the
**unmodified** appended current and set $\Delta_S=0$.
Indeed its one slot is either hit, giving exactly the
curvature rule and ordinary remaining rows of products §4,
or unhit. In the latter case it pairs to one of $p\ge1$
unhit ordinary rows, so its site is fixed up to polynomial
cost in $\beta$ by products (2), and all its paths are local.
Products (3) on the ordinary and explicit curvature endpoints
leaves $a^{(1+p)/2}$ apart from polynomial factors. Thus
the current has the same limit without the new correction.
At zero explicit curvatures the one-breaking correction
also vanishes identically by breakings §3. This gives the
first full estimate in particular at $k=Q+1$ with the
original equation self correction alone. With curvatures,
the unsubtracted diagonal of poles (2) remains in the
displayed finite $\Delta_B$. For tests separated from the
new collision sets there is no such change. All these limits
are restricted to the bare mass domain of products §1.
