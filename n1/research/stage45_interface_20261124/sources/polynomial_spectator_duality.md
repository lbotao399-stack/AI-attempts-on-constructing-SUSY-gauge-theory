# Polynomial gauge spectators and the complete physical source norm

**24 November 2026. Human operator: Li Botao. Author: ChatGPT, GPT-6
Astra Pro, operator-extraction agent.**

Task: stage45-complete-interface-20261124, [Issue 74](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/74),
the bounded child of [Issue 72](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/72#issuecomment-7151659336).
Route and unchanged milestone: Wilson–Majorana, C14.
Input: a573a6a4aab8412655530317e6e4fae2dac7e617.
This is an exact finite-cutoff normalization-interface theorem, not a
uniform bound on the critical signed-mass functional.

The existing [signed-mass boundary, equation (9)](../../stage35_followup_20261124/sources/signed_mass_transfer_boundary.md)
already observes that the empty coefficient of the gauge-integrated
absolute source norm contains \(Z_{\rm abs}(m)/Z_m\). The result here is
stronger in a different direction: **polynomial** spacetime gauge
spectators of compact supremum at most one recover that same absolute
norm, coefficient by coefficient and for the complete finite source
polynomial. A discontinuous sign spectator is unnecessary.

The concurrent [PR 73 smooth-spectator theorem](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/666f5a0dbfa2b79e97d8958f76fa791bce7504b5/n1/research/critical_closure_20261125/sources/smooth_spectator_normalization.md)
independently proves the degree-zero supremum with the analytic witness
\(w_m/\sqrt{w_m^2+\epsilon^2}\), its sharp error, and exact decorated
blocking. That basic necessity is shared. The additional content here
is the finite **polynomial** witness, its degree/error accounting, the
whole external-source coefficient duality, the analytic-norm cost,
and the explicit simultaneous multi-level contact dictionary.

## 1. The actual original source polynomial

Use the canonical Wilson field, charge matrix, oriented measure and
left-source convention of
[exact blocking, equations (1)–(8)](../../stage30_20261124/wilson/exact_blocking.md).
For the original source rows \(F\), retain
\[
 P_m(U,\eta)=
 \int d_C\lambda\,
 \exp\!\left[-\frac12\lambda^TCD_W(m;U)\lambda+\eta^TF(U)\lambda\right].
 \tag{1}
\]
The four-component spinor indices are unchanged. Equation (1) is a
terminating source polynomial on the full Majorana space; no inverse of
the physical Wilson matrix appears. Its empty coefficient is
\[
 [1]P_m(U,\eta)=\frac{\operatorname{Pf}(CD_W(m;U))}
                         {\operatorname{Pf}(C)}.
 \tag{2}
\]

The source label \(I\) below is an ordered subset of the prescribed
external tags, as in the existing complete coefficient norm. Write
\(J_I(U)=[\eta_I]P_m(U,\eta)\). These are source coefficients, not a
spinor decomposition of the action. For elementary sources and finite
parallel-transport source rows, every \(J_I\) is a polynomial in the
real quaternion coordinates of the original compact links.
Adjoint transport is polynomial of degree two in those coordinates;
the finite Berezin integral preserves polynomiality.

The positive scalar gauge weight is exactly
\(e^{-S_W(U)/g^2}\). Work on the physical antiperiodic thermal domain
\(|m|\le1/2592\), where the existing
[thermal normalization theorem, equation (8)](../../stage30_20261124/wilson/axial_mass/thermal_mass_endpoint.md)
proves \(Z_m>0\). The algebraic result also applies to any other
parameters for which this same physical denominator is positive; no
critical-mass containment is asserted.

## 2. An explicit bounded polynomial witness

Fix any one coefficient \(J\). The letter \(M\) in this section is a
real scalar upper bound \(M\ge\sup_U|J(U)|\), with \(M>0\), and not a
fermion matrix. Define the positive binomial coefficients
\[
 a_k=\frac{\binom{2k}{k}}{4^k},\qquad
 \frac{a_{k+1}}{a_k}=\frac{2k+1}{2k+2}.
 \tag{3}
\]
For every integer \(n\ge0\), the following is a polynomial spectator:
\[
 A_n(U)=\frac{\overline{J(U)}}{M}
       \sum_{k=0}^{n}a_k
          \left(1-\frac{|J(U)|^2}{M^2}\right)^k.
 \tag{4}
\]
Conjugation in (4) conjugates the coefficients of a polynomial in real
link coordinates. Thus (4) is in the same real-coordinate polynomial
algebra. If \(J\) is gauge invariant, \(A_n\) is gauge invariant.

At a fixed configuration put \(t=|J(U)|/M\), so \(0\le t\le1\).
This temporary real variable is used only in the scalar proof.
The binomial identity, including its positive coefficients, gives
\[
 \sum_{k=0}^{\infty}a_k(1-t^2)^k=\frac1t
 \quad(0<t\le1).
 \tag{5}
\]
Consequently
\[
 |A_n|=t\sum_{k=0}^{n}a_k(1-t^2)^k\le1,\qquad
 A_nJ=M t^2\sum_{k=0}^{n}a_k(1-t^2)^k
                         \ \uparrow\ M t=|J|.
 \tag{6}
\]
At \(t=0\), both sides of the second statement are exactly zero.
The witness never divides by \(J\), and is defined on every physical
zero-mode or saturated-source configuration.

There is a uniform, explicit error. Since \(a_k\) decreases,
\[
 \begin{split}
 0\le |J|-A_nJ
 &=M t^2\sum_{k=n+1}^{\infty}a_k(1-t^2)^k\\
 &\le M a_{n+1}(1-t^2)^{n+1}
 \le M a_{n+1}
 \le \frac{M}{\sqrt{n+2}} .
 \end{split}
 \tag{7}
\]
The geometric-tail step is taken at \(t>0\); its final bound extends to
\(t=0\), where the error is zero. For the last inequality, induction
from \(a_0=1\) proves \(a_k^2\le1/(k+1)\):
\[
 4(k+1)^3-(2k+1)^2(k+2)=3k+2\ge0.
 \tag{8}
\]
If \(J\) has total polynomial degree at most \(d\), (4) has degree at
most \((2n+1)d\). This finite degree is permitted to increase as the
requested accuracy increases.

## 3. Exact scalar duality and its normalized error

Let the supremum below range over polynomial spectators whose
supremum on the complete compact gauge space is at most one. The
triangle inequality is one direction. Equations (4)–(7) prove the
other direction:
\[
 \boxed{\displaystyle
 \sup_{\substack{A\ {\rm polynomial}\\ \sup_U|A|\le1}}
 \left|\frac1{Z_m}\int dU\,e^{-S_W(U)/g^2}A(U)J(U)\right|
 =
 \frac1{Z_m}\int dU\,e^{-S_W(U)/g^2}|J(U)|.}
 \tag{9}
\]
In fact the explicitly constructed \(A_n\) has error at most
\[
 \frac{M a_{n+1}}{Z_m}\int dU\,e^{-S_W(U)/g^2}.
 \tag{10}
\]
Equation (10) is an exact fixed-cutoff estimate. Neither \(M\) nor the
ratio in (10) is silently assumed uniform in cutoff or volume.

For the empty source coefficient (2), equation (9) becomes
\[
 \boxed{\displaystyle
 \sup_{\substack{A\ {\rm gauge\!-\!invariant\ polynomial}\\
                  \sup_U|A|\le1}}
       |\langle A\rangle_m|
       =\frac{Z_{\rm abs}(m)}{Z_m}.}
 \tag{11}
\]
The restriction to gauge-invariant witnesses does not change this
identity, because (2) and every witness (4) are gauge invariant.
The normalized signed empty coefficient itself is one. Equation
(11) concerns the norm of the functional on its spectator algebra,
which is a different statement.

Thus a uniform bound against **all** polynomial spacetime gauge
spectators charged only their compact supremum is already a uniform
absolute-to-signed normalization bound. A theorem for physical
time-slice insertions does not imply (11) without a bound for this
larger spectator algebra.

## 4. All source coefficients, with no degree cutoff

Give each prescribed external tag its existing nonnegative radius
\(\rho_j\), and use the existing complete absolute coefficient sum
\[
 \|P_m(U,\cdot)\|_{\rho}
   =\sum_I\left(\prod_{j\in I}\rho_j\right)|J_I(U)|.
 \tag{12}
\]
The sum includes the empty subset, every parity-allowed coefficient,
every identically zero coefficient, and every saturated minor. The
number of external tags is arbitrary and finite.

Allow one polynomial dual spectator \(A_I\) for each source
coefficient. Then
\[
 \boxed{\begin{split}
 &\frac1{Z_m}\int dU\,e^{-S_W/g^2}\|P_m(U,\cdot)\|_\rho\\
 &=\sup_{\substack{A_I\ {\rm polynomial}\\
                         \sup_U|A_I|\le1\ {\rm for\ every}\ I}}
 \left|\frac1{Z_m}\int dU\,e^{-S_W/g^2}
       \sum_I\left(\prod_{j\in I}\rho_j\right)A_I(U)J_I(U)\right|.
 \end{split}}
 \tag{13}
\]
For the lower bound choose (4) independently for every nonzero
\(J_I\), with \(M_I\ge\sup|J_I|\). Set \(A_I=0\) only when
\(J_I\) is identically zero; this merely gives the zero functional on
an already zero coefficient. Each summand of the resulting pairing
is nonnegative and increases to its term in (12). The explicit error
for a common \(n\) is
\[
 \frac{a_{n+1}}{Z_m}
   \left(\int dU\,e^{-S_W/g^2}\right)
   \sum_{I:\,J_I\ne0}
       \left(\prod_{j\in I}\rho_j\right)M_I.
 \tag{14}
\]
Only finiteness of the prescribed exterior algebra is used. There is
no estimate whose proof stops at quadratic or quartic degree.

Equation (13) concerns the stated canonical coefficient companion
norm. It does not identify that norm with the invariant projective
exterior norm used elsewhere in C10. The empty-coefficient conclusion
(11) applies to any full source norm dominating the scalar
coefficient. Nor does (13) impose gauge invariance on each coordinate
coefficient of an open, covariant source tensor. For gauge-invariant
source words the corresponding witnesses are invariant; (11) already
gives the physical scalar obstruction without this qualification.

## 5. Why a fixed analytic/support norm is a different hypothesis

All \(A_n\) are polynomial, hence analytic. Their compact supremum is
at most one; a common analytic coefficient norm need not be bounded.
For any submultiplicative coefficient norm invariant under conjugating
the coefficients, let \(B=\|J\|/M>0\). Directly from (4),
\[
 \|A_n\|
 \le B\sum_{k=0}^{n}a_k(1+B^2)^k
 \le \frac{(1+B^2)^{n+1}-1}{B}.
 \tag{15}
\]
This is an upper envelope, not an assertion of exponential growth.

There is also a concrete lower bound at a regular zero. If a real
analytic one-parameter link curve satisfies \(J(0)=0\) and
\(J'(0)\ne0\), differentiating (4) gives exactly
\[
 A_n'(0)=\frac{\overline{J'(0)}}{M}
                 \sum_{k=0}^{n}a_k
          =\frac{\overline{J'(0)}}{M}(2n+1)a_n.
 \tag{16}
\]
The summation identity follows by induction from (3). Moreover
\[
 a_n^2\ge\frac1{4n+1},\qquad
 (2n+1)^2(4n+5)-4(n+1)^2(4n+1)=1.
 \tag{17}
\]
If a complete analytic coefficient norm gives that curve a fixed
positive radius \(r\), it therefore obeys
\[
 \|A_n\|_r
   \ge \frac{r|J'(0)|}{M}\frac{2n+1}{\sqrt{4n+1}}.
 \tag{18}
\]
This diverges with \(n\). The hypothesis of a regular zero in (16)
is explicit; no regular-zero geometry for the physical Wilson
Pfaffian is inferred here.

Support weights likewise retain the entire actual support of \(J\)
and its products. Equations (11) and (13) cannot be turned into an
obstruction to a theorem charging these analytic/support costs.
They identify precisely the stronger claim that would charge only
the compact supremum.

For use with a nonpolynomial coefficient, there is a quantitative
version requiring no unproved interchange. Suppose a polynomial \(p\)
satisfies \(\sup|p-J|\le\epsilon\). Build (4) from \(p\), with
\(M\ge\sup|p|\). Its supremum is at most one and
\[
 \left|\int dU\,e^{-S_W/g^2}
               \bigl(A_n(p)J-|J|\bigr)\right|
 \le (2\epsilon+M a_{n+1})
                         \int dU\,e^{-S_W/g^2}.
 \tag{19}
\]
The two \(\epsilon\) terms follow from
\(|A_n(p)(J-p)|\le\epsilon\) and
\(\bigl||p|-|J|\bigr|\le\epsilon\). Any proposed polynomial
approximation of an admitted compact-input coefficient must supply
its own actual error and norm cost.

## 6. Exact finite control and the unproved physical estimate

The companion
[complete verifier](verify_polynomial_source_interface.py) checks the
binomial recurrences and both induction identities, exact Haar
moments for a signed twelve-coordinate Majorana control, and complete
two-level blocking/source contact identities. Its
[certificate](polynomial_source_interface_certificate.json) gives the
executed finite scope.

In that algebraic control the oriented scalar coefficient is
\(J(U)=x_0+1/2\), with \(x_0\) the scalar quaternion coordinate of a
single Haar \(SU(2)\) link. The other five canonical Majorana pairs
have unit scalar coefficient. All twelve coordinates and all source
degrees remain. Direct integration gives
\[
 \int dU\,J=\frac12,\qquad
 \int dU\,|J|=\frac16+\frac{3\sqrt3}{4\pi},\qquad
 \frac{\int|J|}{\int J}
            =\frac13+\frac{3\sqrt3}{2\pi}>1.
 \tag{20}
\]
The one-coordinate Haar density used for this exact calculation is
\(2\sqrt{1-x_0^2}/\pi\) on \([-1,1]\); its even moments are
\(\binom{2k}{k}/[4^k(k+1)]\). The control is not asserted to be a
Wilson thermal lattice. It checks the constructive duality and
saturation mechanism, and proves no growth of the actual physical
ratio.

**Remaining C14 estimate.** On a mass domain containing the actual
interacting critical trajectory, either bound the complete quantity
in (13), including (11), or prove that the construction's required
source family belongs uniformly to a physically sufficient, smaller
norm with all original coefficients transported exactly. The
[complete-history companion](complete_history_transport.md) gives
that transport and a precise sufficient physical-word condition.
Neither alternative is supplied by this finite-cutoff duality theorem.
