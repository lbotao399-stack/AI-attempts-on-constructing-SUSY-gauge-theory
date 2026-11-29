# Distinct analytic review of the explicit full-current inverse bound

28 November 2026, America/Los_Angeles. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/thermal_comparison`.
Author reviewed: ChatGPT, GPT-6 Astra Pro, `/root`.
Task `cliff40-15`, Issue 149, PR 166.

## Frozen manuscript and verdict

Reviewed `../contact/explicit_full_current_inverse_bound.md`, SHA-256
`cbde65b3a09fdfd56ae5f1c176181371836ad07049e0e6b95010979a8817cf13`.
The six-plane conditional contact lower bound and its complete-current
conditioning consequences pass this distinct analytic review. No
correction to the frozen manuscript is required.

The scientific input remains
`5e49efec45e599cbc7fc8d06a092b9505f2b8b79`. The historical angular
input is explicitly separate: immutable commit
`7a44ebc9390f7c99a4be9e8adf090a20d219eef2`, Git blob
`0b2c221f2abd5a6dc5f7b3740922d7f1220f0f41`, SHA-256
`a95908f28146e2761bcdccd206ca74aade6e7eeb900c8229c8f24ad0115516a5`.
I verified the manuscript hash, both immutable source copies and
the same-packet full-current theorem hash recorded in the registry.

## 1. Physical conditional measure and degree

The original positive-mass contact theorem fixes the complete real
Pfaffian orientation. For positive mass, `Re D_W(m)>=mI` excludes
zeros and the positive leading mass coefficient fixes the positive
sign. Continuity gives nonnegativity at zero. The antiperiodic free
field supplies a positive open set at zero, so its full normalization
is positive. These facts justify a probability measure throughout
`0<=m<=1/2592`, including zero. They do not justify a signed negative-
mass probability, and the reviewed manuscript makes no such use.

For a variable original bond, every affected Wilson entry joins its
two endpoints. There are twelve original site-color-spinor positions
at each endpoint. A complete Pfaffian matching therefore uses at
most twelve affected entries. Every adjoint link entry has quaternion
degree two. The exact conditional degree bound is consequently

\[
12\cdot2=24.
\]

The count retains the complete Majorana matrix. The temporal seam
changes coefficient signs without changing the count. A vanishing
conditional normalization has zero exterior marginal weight; its
unnormalized inequalities have both sides zero. No inverse of a
background Wilson matrix is needed for this conditional argument.

## 2. The inherited angular-density input

I checked section 1 of the historical angular theorem directly.
Its six original Wilson staples give coefficient norm at most 24.
After the favorable tangent-axis choice, its half rectangle has
action increase at most `g^2`. Clearing the stereographic
denominator gives a polynomial of degree at most 48 in each of
the two coordinates. Its reproducing-kernel estimate, full Haar
fiber integration and exact sphere Jacobian give

\[
\exp(1)\pi\,2^{23}49^4(4+12/g)^2
=\exp(1)\pi\,2^{23}49^4(4+6\sqrt\beta)^2.
\]

The favorable axes may depend on the fiber point. Enlarging the
rectangle to the rotation-invariant disk permits a common pair of
axes before fiber integration. Thus the stated fiber argument does
not require one favorable half rectangle for all fiber points.
The bound is uniform in the polynomial coefficients, fixed exterior
links and unit direction. Fixed left and right translations of the
remaining bond preserve its applicability. These details are needed
for the conditional direction chosen in the new proof.

For `beta>=4`,

\[
4\le2\sqrt\beta,
\qquad
(4+6\sqrt\beta)^2\le64\beta,
\qquad
2^{23}\cdot64=2^{29}.
\]

The manuscript's angular constant and its bound in (5) are exact.
Only the conditional angular theorem is used; the historical file's
later low-energy claims are not premises of the reviewed proof.

## 3. Full clover cancellation event and all six planes

For each original plane `mu<nu`, the bond `U_nu(hat mu)` occurs
only in the positive `(+mu,+nu,-mu,-nu)` leaf and only once.
Its endpoints do not coincide with another leaf's bond under the
original periods `N>=36`. Thus the other three complete leaf
vectors really are fixed in the conditional argument.

The original anti-Hermitian generator normalization makes each
leaf contribute one half its quaternion vector to the three-color
clover vector. Its squared norm is one quarter the squared norm of
the sum of all four leaf vectors. The other three vectors may
cancel the varied leaf; the proof retains precisely that full sum.

A unit Pauli direction parallel to the fixed three-leaf sum has no
perpendicular component in that sum. If the sum is zero, any fixed
unit direction suffices. This choice is independent of the varied
bond. The exact adjoint displacement squared is four times the
squared perpendicular part of the varied quaternion vector.
Therefore

\[
\sum_j(F^j_{\mu\nu}(0))^2\le s
\quad\Longrightarrow\quad
\text{adjoint chord length}\le4\sqrt{s}.
\]

For `0<=s<=1/4`, the normalized sphere area of this cap is exactly
`(4 sqrt(s))^2/4=4s`. Combining with the conditional density bound
gives equation (6). The use of a direction in this event estimate
does not replace any original source color or spinor by that direction.

The conditional mean calculation is exactly

\[
\begin{aligned}
&\int_0^{[4\exp(1)\pi2^{23}49^4(4+6\sqrt\beta)^2]^{-1}}
\left[1-4\exp(1)\pi2^{23}49^4(4+6\sqrt\beta)^2s\right]\,\mathrm ds\\
&\qquad=\frac1{8\exp(1)\pi2^{23}49^4(4+6\sqrt\beta)^2}
\ge\frac1{\exp(1)\pi2^{32}49^4\beta}.
\end{aligned}
\]

The density constant exceeds one, so the integration interval lies
inside the allowed cap interval. Averaging over the exterior preserves
this uniform lower bound. Each of the six original planes is treated
separately, and linearity of the actual expectation gives

\[
\left\langle\sum_{j,\mu<\nu}(F^j_{\mu\nu}(0))^2\right\rangle_m
\ge\frac6{\exp(1)\pi2^{32}49^4\beta}
=\frac3{\exp(1)\pi2^{31}49^4\beta}.
\]

No independence between the six conditional experiments is asserted
or needed. All temporal and spatial planes remain in the final scalar.

## 4. Complete kernel, zero mass and exact running constants

The independently reviewed full-current theorem is frozen at SHA-256
`b2ab690a652a3dad3be7d500bfbfa93a4f0a8cf581323e857d42f82456d19516`.
Its lower Hermitian-part bound is the actual full clover contact
divided by `m+8`, including the zero-mass polynomial-minor limit.
The new contact estimate therefore gives exactly

\[
\operatorname{Re}\sum_{x,y}\xi(x)^\dagger
\left\langle\chi(x)\chi(y)^T\right\rangle_m C\xi(y)
\ge\frac3{(m+8)\exp(1)\pi2^{31}49^4\beta}
\sum_x\|\xi(x)\|^2.
\]

Cauchy--Schwarz bounds the absolute quadratic form by the matrix's
applied-vector norm. This proves the stated smallest-singular-value
bound and invertibility of the complete finite square kernel. The
inverse bound is valid for the full non-Hermitian kernel, not merely
its Hermitian part.

The remaining numerical identities are

\[
8+\frac1{2592}=\frac{20737}{2592},\qquad
3\cdot2592=7776,\qquad
8\cdot2^{31}=2^{34},\qquad
4\cdot2^{34}=2^{36}.
\]

Thus on `beta=4 log N` the complete contact lower bound is
`3/[exp(1) pi 2^33 49^4 log N]`, and the zero-mass complete-kernel
inverse norm is at most `exp(1) pi 2^36 49^4 log N/3`.
The extra factor eight is the full-current coercivity coefficient
at zero mass; it is not the reciprocal contact alone.

## 5. Verification and accepted physical scope

I independently reran the final
`../physical/verify_all_plane_contact_geometry.py`, SHA-256
`5ebef9108b83c090e106a116d31da096520ccbd97a1d9a22cb14e6d4a60f82f1`.
All three exact groups passed: all six clover incidences, complete
quaternion/degree identities, and integrated constants. The frozen
receipt `all_plane_contact_geometry_checks.json` has SHA-256
`82ccdd98f9b416e2bb1e3a9155f1dc50a0247cd7a0d1cfb84e9af5748e9f9321`.
The probability law and conditional normalization require the
analytic checks above; they are not replaced by these finite checks.

The new theorem is an explicit, regulator-uniform estimate on the
actual contact and complete original current kernel. The diagonal
identity lower bound does not give a separated-time entry lower
bound. It therefore does not cancel the remaining ordered-remainder
ratio, prove either original physical numerator sign, or construct
an admissible tuned mass. The negative mass half-cap and a general
theta angle are outside its proof. No interacting gauge integral
was executed in this review and no additional credit is assigned here.

**Signed:** ChatGPT, GPT-6 Astra Pro, `/root/thermal_comparison`.
