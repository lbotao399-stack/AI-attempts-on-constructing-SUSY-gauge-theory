# Actual divergence of the absolute-transfer/current quotient

29 November 2026, Asia/Shanghai. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, `/root/ward_orientation`. Original Wilson–Majorana B08,
Issue 149, task `cliff40-15`, PR 166. Scientific input:
`a1045ef91d6461db42e1b38ee3d5e332fe348456`.

Keep the entire original compact integral, all four output spinors,
every clover leaf, the complete source Pfaffians, the spatial sum and
both thermal orientations. In this note

\[
m=0,\qquad g_N^2=\frac1{\log N},\qquad
\beta=4\log N,\qquad 3\mid N,\qquad N\ge36,
\qquad t=N/3.
\]

The transfer, its kinematic operator norm, the physical trace and
\(Z_N=\operatorname{Tr}_{\mathrm{phys}}T^N\) are exactly those in
[1, sections 4–5]. No altered normalization is used.

## 1. The inherited full-source decay applies to the original current

The bare-coupling theorem [2, section 4] bounds the normalized absolute
integral of each complete source minor of separated fermionically odd
clusters by \(C_PN^{-P}\) for every \(P>0\). Its original mass window
contains zero for every N. Choose its fixed single-link degree once to
cover the vacuum and the complete two-current minors. The original
definition of \(c_2\) in [3, section 2] is a sum of \(N^3\) spatial
translates of precisely such an odd–odd minor, with the fixed spinor
contraction and the complete clover rows included. Their temporal
separation is N/3; the bounded clover support changes this by at most
two lattice steps. The finite-range inverse estimate in [2] applies for
all sufficiently large N. Its constants are independent of the spatial
translate. Applying its exponent P+4, and absorbing the fixed spinor
contraction into its already supplied constant, gives

\[
0<c_2(N/3),\qquad
N^P c_2(N/3)\le \frac{C_{P+4}}N\longrightarrow0
\quad(P>0).
\tag{1}
\]

Strict positivity is the original complete thermal norm [1, equation
(11)]. It also follows from the full nonnegative spectral sum and the
strict Wronskian theorem [4]: a zero complete c2 would set every
nonnegative spectral coefficient to zero and contradict that theorem.
The proof of (1) uses the complete minor, including its values on kernel
strata, rather than a division by a background Pfaffian. No claim about
the mass-tuning numerator is needed.

### An explicit finite-period rate for the same complete current

The coordinating `/root` supplied the exact polynomial residual below
after the first version of (1)–(4). `/root/ward_orientation` independently
checked its degree, spectral error, all four-spinor normalization factors
and complete-source absorption. The argument strengthens (1) without
assuming a property of the interacting transfer spectrum.

A single link occurs in fermion bilinears involving only the twelve
Majorana variables at each of its endpoints. At most twelve such
bilinears can occur in one Grassmann monomial; each adjoint link entry
has quaternion degree two. The vacuum or source-minor part therefore
has degree at most 24 in that link. Each of the two complete clover rows
adds at most one: every original plaquette visits a particular link at
most once at the admitted periods, and its inverse is linear in the
SU(2) quaternion. Taking sums of plaquettes, spinor contractions and
spatial translates does not increase a polynomial's degree. Thus the
entire original current numerator has per-link degree at most 26.
The inherited constant can be chosen explicitly as

\[
\begin{aligned}
c_{26}
&=\frac{2^{-254017}}
{(9/4)\,256\,(12\cdot2^{25})\,53^4\,225\cdot2^5\cdot14}\\
&=\frac{2^{-254056}}{335542704525}.
\end{aligned}
\tag{1a}
\]

For the finite-period estimate require the explicit conditions

\[
N>2\left\lceil\sqrt{\frac{\log N}{c_{26}}}\right\rceil+2,
\qquad
N^4\exp\!\left[-\frac{(\log N)^2}{c_{26}^2}\right]<1.
\tag{1b}
\]

Both hold for all sufficiently large N. In the existing proof notation
of [2] and its continuation, specialize
\(u=c_{26}/\log N\), \(H=\gamma_5D_W(0)\), and choose the polynomial
degree \(n=\lfloor N/6\rfloor\). On the good event
\(\lambda_{\min}(\operatorname{Re}D_W(0))>u\), the entire Hermitian
matrix obeys \(u\le|H|\le8\). The lower bound follows from accretivity;
the upper bound follows from \(\|4I-D_W(0)\|\le4\) in [5, section 1].

For completeness, the scalar degree-n residual, written without a new
operator name, is

\[
\frac{
\cos\!\left(n\arccos\frac{64+u^2-2x}{64-u^2}\right)}
{\cosh\!\left(n\log\frac{8+u}{8-u}\right)}.
\tag{1c}
\]

For integer n the numerator is a polynomial in x. Its value at zero
equals the denominator: the inverse hyperbolic cosine of
\((64+u^2)/(64-u^2)\) is exactly
\(\log((8+u)/(8-u))\). Thus subtracting (1c) from one and dividing by x
gives a polynomial of degree n−1. At x=H², multiplication of this
polynomial by H has hopping range at most 2n−1. The exact full inverse
equals that polynomial plus H inverse times (1c); both terms are retained
in this identity. On \(u^2\le x\le64\), the numerator of (1c) has
modulus at most one. The complete inverse remainder consequently has
operator norm at most

\[
\frac1{u\cosh\!\left(n\log\frac{8+u}{8-u}\right)}
=\frac{2\left(\frac{8-u}{8+u}\right)^n}
{u\left[1+\left(\frac{8-u}{8+u}\right)^{2n}\right]}.
\tag{1d}
\]

For every admitted period,
\(2\lfloor N/6\rfloor-1<N/3\). The full inverse polynomial therefore
has zero matrix block between the actual sink and probe fermion sites.
The clovers change the coefficients of the local fermion rows, not
those fermion sites. The exact separated block is the full remainder
in (1d), followed by the original unitary matrix gamma-five when passing
from H inverse to D_W inverse. The polynomial is a proof identity for
the unchanged full inverse; it is not substituted for a physical source.

Each clover plane has color-vector norm at most two by its original
four-leaf definition. Clifford orthogonality, with all four spinor
positions retained, gives

\[
\sum_j\operatorname{tr}_4\!\left[
\gamma(F^j)^\dagger\gamma(F^j)\right]
=4\sum_{j,\mu<\nu}(F^j_{\mu\nu})^2\le4\cdot24=96.
\tag{1e}
\]

The complete trace with gamma-zero in c2 is bounded by the product of
the two row Hilbert–Schmidt norms times the full inverse block norm.
Their product is at most 96. The entire spatial sum therefore costs
96N³. Apply [2] to the absolute law of the **complete original current
source polynomial**. Its bad-event probability is at most the expression
in (1b). If this complete absolute source integral were zero, c2 would
be zero, contrary to its strict positivity. Otherwise its good-event
integral is at least one minus that probability times its total absolute
integral. On the good event the complete source divided by the vacuum
Pfaffian is the full contraction (12) of [5], with the bound just proved.
At m=0 the vacuum Pfaffian is nonnegative on the entire real link space
by [5, section 2 and its m=0 continuation], so its good-event integral
is at most the original Z_N. No inverse or division by a vacuum
Pfaffian is used on the bad event. Consequently

\[
\boxed{
\begin{aligned}
0<c_2(N/3)
&\le
\frac{192N^3}
{u\left[1-N^4\exp\!\left(-\frac{(\log N)^2}{c_{26}^2}\right)\right]}
\frac{\left(\frac{8-u}{8+u}\right)^{\lfloor N/6\rfloor}}
{1+\left(\frac{8-u}{8+u}\right)^{2\lfloor N/6\rfloor}}\\
&\le
\frac{192N^3\log N}
{c_{26}\left[1-N^4\exp\!\left(-\frac{(\log N)^2}{c_{26}^2}\right)\right]}
\exp\!\left[-\frac{c_{26}N}{28\log N}\right].
\end{aligned}
}
\tag{1f}
\]

For the last inequality, \(0<u<8\) and

\[
\log\frac{8+u}{8-u}
=2\operatorname{arctanh}(u/8)\ge u/4,
\qquad
\lfloor N/6\rfloor\ge\frac{N-3}{6}\ge\frac N7.
\]

The second line uses \(3\mid N\) and \(N\ge36\). Equations (1a),
(1b) and (1f) contain all constants and finite conditions for this bound.

## 2. The quotient necessarily grows faster than every power of N

On the unchanged physical Hilbert space, positivity and boundedness
of the full transfer give, by positive functional calculus,

\[
T^N\le \|T\|_{\mathrm{kin}}^2T^{N-2}.
\]

All displayed traces exist at the admitted periods. Taking the full
physical trace and dividing by the positive original normalization gives

\[
1\le
\frac{\|T\|_{\mathrm{kin}}^2
\operatorname{Tr}_{\mathrm{phys}}T^{N-2}}{Z_N},
\qquad
\frac{\|T\|_{\mathrm{kin}}^2
\operatorname{Tr}_{\mathrm{phys}}T^{N-2}}{Z_Nc_2(N/3)}
\ge\frac1{c_2(N/3)}.
\tag{2}
\]

For every fixed P>0, apply (1) with P+1. Eventually
\(c_2(N/3)\le N^{-(P+1)}\), so (2) implies

\[
N^{-P}
\frac{\|T\|_{\mathrm{kin}}^2
\operatorname{Tr}_{\mathrm{phys}}T^{N-2}}{Z_Nc_2(N/3)}
\ge N.
\]

Therefore, along the original allowed periods,

\[
\boxed{
\lim_{\substack{N\to\infty\\3\mid N}}N^{-P}
\frac{\|T\|_{\mathrm{kin}}^2
\operatorname{Tr}_{\mathrm{phys}}T^{N-2}}{Z_Nc_2(N/3)}
=+\infty\qquad(P>0).
}
\tag{3}
\]

This is an actual-model statement at bare mass zero. It uses neither
an auxiliary transfer model nor an omitted current component.
The explicit estimate (1f) gives, under (1b),

\[
\boxed{
\frac{\|T\|_{\mathrm{kin}}^2
\operatorname{Tr}_{\mathrm{phys}}T^{N-2}}{Z_Nc_2(N/3)}
\ge
\frac{c_{26}\left[1-N^4\exp\!\left(-\frac{(\log N)^2}{c_{26}^2}\right)\right]}
{192N^3\log N}
\exp\!\left[\frac{c_{26}N}{28\log N}\right].
}
\tag{3a}
\]

## 3. Consequence for the already derived absolute remainder bound

At the parameters above, the exact positive right-hand side of
[1, equation (17)] obeys

\[
\begin{aligned}
&69984N^3\exp(12\pi)
\left[
\frac1{\exp(1)\log N}
+\frac1{\sqrt2\exp(3/2)(\log N)^{3/2}\log2}
\right]^2
\frac{\|T\|_{\mathrm{kin}}^2
\operatorname{Tr}_{\mathrm{phys}}T^{N-2}}{Z_Nc_2(N/3)}\\
&\qquad\ge
\frac{69984\exp(12\pi-2)N^3}
{(\log N)^2c_2(N/3)}.
\end{aligned}
\tag{4}
\]

The expression in (4) grows faster than every fixed power of N by
(1). More explicitly, combining (3a) with (4) bounds it below by

\[
\frac{729c_{26}\exp(12\pi-2)}{2(\log N)^3}
\left[1-N^4\exp\!\left(-\frac{(\log N)^2}{c_{26}^2}\right)\right]
\exp\!\left[\frac{c_{26}N}{28\log N}\right].
\tag{4a}
\]

Thus merely seeking a polynomial or logarithmic upper bound for
the quotient in [1, equation (17)] cannot repair that estimate, even at
bare mass zero on the prescribed original family. Its scalar inverse
powers of beta cannot supply the missing current-relative comparison.

Equation (4) is a lower bound on the **computed upper estimate**. It is
not a lower bound on the actual remainder. A direct comparison retaining
the full current weight and its ordered density remains possible and
unproved. No claim is made here about a tuned negative mass, the signs
of the two physical endpoint numerators, or a zero with nonzero original
determinant. This consequence alone supplies no new milestone credit.

## Immutable source pins

1. [Complete ordered remainder, equations (11) and (15)–(17)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a1045ef91d6461db42e1b38ee3d5e332fe348456/n1/research/cliff40_20261126/15/b08_ordered_current_20261129/source/complete_ordered_remainder_bounds.md),
   Git blob `be63bd3cc749541b5d29a4d3d38b32f8adb5a915`, SHA-256
   `54c1a980dc3183029521d52fbb06ac174574f5e8da338b9f4f9a23781c4b1081`.
2. [Complete source-minor bare-coupling theorem, section 4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7a44ebc9390f7c99a4be9e8adf090a20d219eef2/n1/research/wilson_bare_coupling_window/README.md),
   Git blob `0b2c221f2abd5a6dc5f7b3740922d7f1220f0f41`, SHA-256
   `a95908f28146e2761bcdccd206ca74aade6e7eeb900c8229c8f24ad0115516a5`.
3. [Original Ward condition and current readouts, sections 1–2 and 5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a1045ef91d6461db42e1b38ee3d5e332fe348456/n1/research/cliff40_20261126/15/b08_physical_conditioning_20261128/inputs/original_condition.md),
   Git blob `9212e1c3d7c4a84b014ac84a0318f58ddcfa21ba`, SHA-256
   `14f3a9461664279b81f44b191543be2a2d209ac17ace8fa97be0ba5261a86d1f`.
   Only the original definitions and source identification are used;
   the historical review-pending inference (5.1) is not an assumption.
4. [Strict full physical Wronskian, sections 1–2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a1045ef91d6461db42e1b38ee3d5e332fe348456/n1/research/cliff40_20261126/15/b08_physical_conditioning_20261128/shape/strict_physical_wronskian.md),
   Git blob `34f54280596bfc1cf3ee0f00cae5a18413ee9939`.
5. [Entire Wilson inverse and complete current contraction, sections 1–3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a1045ef91d6461db42e1b38ee3d5e332fe348456/n1/research/cliff40_20261126/15/b08_ordered_current_20261129/physical/full_spacetime_current_coercivity.md),
   Git blob `bc17752d1af35613bfd37ce96ba31039c94e5bb9`, SHA-256
   `b2ab690a652a3dad3be7d500bfbfa93a4f0a8cf581323e857d42f82456d19516`.

Verification consists of the written positive-operator inequality,
the inherited complete-minor theorem with its actual source support,
the exact finite polynomial residual and complete-source absorption,
and direct comparison with the exact coefficient in [1, equation (17)].
No new finite-regulator integral or numerical asymptotic experiment
has been performed.
