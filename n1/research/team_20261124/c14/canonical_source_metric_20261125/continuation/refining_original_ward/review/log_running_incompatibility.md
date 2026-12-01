# A quantitative incompatibility for shallow Ward brackets

24 November 2026, America/Los_Angeles, project attribution.
Human operator: Li Botao.
Author: ChatGPT, GPT-6 Astra Pro, delegated agent
`/root/quartic_reference_review`.
Bounded review contribution to the C14-wilson mass interface, Issue14/PR80.
The original PR75 mass condition and the separate relative-conditioning
work in Issue104 retain their existing ownership.

## Statement and exact normalization

Use the complete original PR75 mass-column amplitude \(c_2(m,g)\),
the full electric plus magnetic clover spectator, and \(t=N/3\).
This note concerns its exact compact weak-coupling leading coefficient

\[
\lim_{g\downarrow0}\frac{c_2(m,g)}{12g^2}.
\tag{1}
\]

The factor twelve is the complete four-dimensional spin trace times
the three adjoint colors. It is the same convention used in
[the original-prescription coefficient calculation](../original_ward_refinement_interface.md),
equations (2) and (6)–(9). The limit includes the harmonic curvature
residue of the original compact law.

The immutable mathematical inputs are:

- The original condition, [PR75, sections 1–2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/437bce05fdfb2d49052d14d78b1ffa0555028145/n1/research/team_20261124/b08/README.md),
  blob `9212e1c3d7c4a84b014ac84a0318f58ddcfa21ba`.
  Its author is Claude Code, `claude-fable-5-2`, under Li Botao.
- The original full curvature/fermion formula and actual signed
  separated-source bound, [PR81, equation (4) and section 4 equation (9)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md),
  blob `8e02e5bcfed5d3b941a5ea8b4121582cc4758ed5`.
- The full harmonic normalization, [PR53 thermal curvature covariance](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/548321c0d44bf166c895ad11d69bf25978425a54/n1/research/october_ym_majorana_20261124/wilson/mass_root/thermal_curvature_covariance.md),
  blob `78660ef0b2ac44ae17358003af91832cd066a2a1`.

Fix any \(M>0\) and \(K_0>0\). Take even \(N\) divisible by three,
\(N\ge12\), \(t=N/3\), and the full interval
\(-M/N^4\le m\le0\). For the exact compact-limit identification,
impose \(N^4\ge2592M\); for the elementary lower bound below also
impose \(N^3\ge M\). Then

\[
\lim_{g\downarrow0}\frac{c_2(m,g)}{12g^2}
\ge\frac{3}{4N^4}\left(2-\frac{M}{N^3}\right)
\ge\frac{3}{4N^4}
\quad\left(-\frac{M}{N^4}\le m\le0\right).
\tag{2}
\]

On the actual prescribed coupling \(g_N^2=K_0/\log N\), the original
signed source bound instead gives, uniformly on the same mass interval
for all sufficiently large such periods,

\[
\left|\frac{c_2(m,g_N)}{12g_N^2}\right|
\le\frac{3}{8N^4}.
\tag{3}
\]

Consequently

\[
\boxed{
\left|
\frac{c_2(m,g_N)}{12g_N^2}
-\lim_{g\downarrow0}\frac{c_2(m,g)}{12g^2}
\right|
\ge\frac{3}{8N^4}.}
\tag{4}
\]

This is an actual failure of the proposed coefficient comparison
on these shallow mass windows. In particular it exceeds the
\(1/(100N^8)\) sufficient error budget for the finite Ward certificate
by the exact factor

\[
\frac{3/(8N^4)}{1/(100N^8)}=\frac{75}{2}N^4.
\tag{5}
\]

The zeroth-order error in this single complete original column already
violates a coefficientwise first-derivative error hypothesis. No
conclusion about the sign or existence of the physical Ward ratio
follows from (4).

## Proof of the full finite-period lower bound

For a nonzero spatial momentum, retain the finite-kernel notation
\(a_i=1-\cos q_i\), \(w=\sum_i a_i\) and \(F(t)\) from the main note.
Thus \(0\le a_i\le2\). The magnetic numerator is nonnegative term
by term. The complete electric numerator factors as

\[
\begin{aligned}
&-(3-w/2)w(2+w)
+\frac{2+w}{2}\sum_{i=1}^3 a_i(2-a_i)\\
&\qquad=-(w+2)
 \sum_{i=1}^3(1-a_i/2)\sum_{\substack{j=1\\j\ne i}}^3a_j
\le0.
\end{aligned}
\tag{6}
\]

The finite periodic kernel is positive and its centered time
difference is negative at \(0<t<N/2\). The complete thermal fermion
kernel satisfies \(F(t)>0\) and \(\partial_0^cF(t)<0\) there.
In the original \(c_2\) formula (main note (6)), the first term is
minus the difference of the magnetic and electric curvature sums
times \(\partial_0^cF\). The second term is minus twice the centered
difference of the magnetic sum times \(F\).
Both are therefore nonnegative at every nonzero spatial momentum.
This comparison keeps their full sum; it does not remove any mode
from the original covariance or functional.

At zero spatial momentum, the complete color-divided magnetic and
electric sums are \(1/N\) and \(-2/N\). The latter includes the
nonconstant temporal electric frequencies and the harmonic
contribution. Put \(u=1+m\) only for this zero-momentum calculation.
Then the exact thermal sum gives the contribution to (1)

\[
-\frac{3}{N^4}\partial_0^cF(t)
=\frac{3}{2uN^4}\,
  \frac{u^t+u^{2t}}{1+u^{3t}}.
\tag{7}
\]

Since \(u\in[1-M/N^4,1]\) and \(t=N/3\), Bernoulli's inequality yields

\[
u^t\ge1-\frac{M}{3N^3},\qquad
u^{2t}\ge1-\frac{2M}{3N^3},\qquad
1+u^{3t}\le2,\qquad \frac1u\ge1.
\tag{8}
\]

Combining (7)–(8) proves the first bound in (2). The second follows
from \(N^3\ge M\). The other spatial momenta add nonnegative
contributions, so the result is for the complete original column.

## Actual signed estimate and its explicit constants

Use the constant \(C\) from the pinned PR81 signed-source bound,
not a newly assumed coefficient estimate. At \(g_N^2=K_0/\log N\),
that theorem's scalar gap parameter is
\(m+K_0/(146279772979200\log N)\).
For every fixed \(M,K_0\), its actual finite-volume hypotheses hold
for all sufficiently large periods above. Explicit eventual
sufficient inequalities include

\[
\begin{gathered}
\frac{M}{N^4}\le
 \frac{K_0}{2\cdot146279772979200\log N},\qquad
N>2\left\lceil
 \sqrt{\frac{146279772979200\log N}{K_0}}
 \right\rceil+2,\\
N^{11/2}
\exp\left[
-\frac{146279772979200^2(\log N)^2}{1016064K_0^2}
\right]\le\frac14,\qquad
\frac{K_0}{146279772979200\log N}\le1,\qquad
g_N\le1.
\end{gathered}
\tag{9}
\]

Here the third inequality is precisely the source's
\(\eta N^{3/2}\le1/4\) condition. The positive gap is at least
\(K_0/(2\cdot146279772979200\log N)\), and the time distance in that
theorem is at least \(N/4\).

The signed bound contains
\((1+\eta N^{3/2})/[(1-\eta)(1-2\eta)]\).
Under (9) this is at most
\((5/4)/[(3/4)(1/2)]=10/3\).
Using \(\log(1+b/4)\ge b/5\) for the source's \(0<b\le1\)
gives the exact original-normalization estimate

\[
\frac{N^4|c_2(m,g_N)|}{12g_N^2}
\le
\frac{5C\cdot146279772979200}{9K_0^2}
N^4(\log N)^2
\exp\left[
-\frac{K_0N}{40\cdot146279772979200\log N}
\right].
\tag{10}
\]

All conditions and (10) are uniform over
\(-M/N^4\le m\le0\). A sufficient final condition for (3) is

\[
N^4(\log N)^2
\exp\left[
-\frac{K_0N}{40\cdot146279772979200\log N}
\right]
\le
\frac{27K_0^2}{40C\cdot146279772979200}.
\tag{11}
\]

For every fixed \(M,K_0\), (9) and (11) hold eventually. In (11)
the logarithm of its left side is
\(4\log N+2\log\log N
-K_0N/(40\cdot146279772979200\log N)\), which tends to minus
infinity. This proves (3). The triangle inequality with (2) proves
(4), and (5) is exact arithmetic.

The argument uses PR81's actual signed source estimate for the
original physical thermal measure. It does not replace it by the
ordered limit, a positive absolute-Pfaffian ensemble, or a different
mass condition.

## Scientific scope and independent check

The finite original-prescription stable roots remain valid in
their fixed-period, sufficiently-small-positive-coupling scope.
Equations (2)–(5) show why this particular coefficientwise
continuation cannot supply a critical trajectory at prescribed
logarithmic running while \(N^4|m|\) remains bounded.
They neither exclude a negatively displaced interacting critical
root nor disprove B08.

The main packet's author, GPT-6 Astra Pro agent
/root/quartic_full_space_review, independently checked (6)–(8),
the normalization of the zero spatial contribution, and the exact
factor (5) before integration. The coordinating agent is the separate
reviewer of this additional result. The present author's review of
the main interval packet excludes this author's own new inequality
from its independent mathematical acceptance.
