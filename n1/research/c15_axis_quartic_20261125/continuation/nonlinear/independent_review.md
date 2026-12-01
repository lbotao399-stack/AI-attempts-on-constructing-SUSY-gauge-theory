# Independent AI review of the full nonlinear variational reference

Human operator: Li Botao. Reviewer: ChatGPT, GPT-6 Astra Pro, coordinating
agent. Author reviewed: the separately tasked quartic_reference_review
agent. Date: 24 November 2026 (America/Los_Angeles). Issue #68.
This is an independent AI mathematical and scope review, not external
human refereeing or formal verification.

Reviewed proof Git blob:
f8fb9a64c1bc4e0d685a731d35a81d7a7fb13ada.
Its exact input sources and the author's finite replay are pinned in
[source_manifest.json](source_manifest.json).

**Decision: accept the analytic chart and rooted local bound at each
fixed finite depth, uniformly in volume and flat holonomy.**

## 1. Complete coordinates and atom estimates

The proof uses the original compact history with all 81 paths in every
mean. In compatible nested forest frames, each earlier link is the
product of its relative factor and at most one inherited factor per
later level. A plaquette therefore uses at most \(4(j+1)\) factors,
and a transition word at most \(20(j+1)\). The union of one transition's
paths fits in two adjacent cubes, giving the stated conservative
coordinate, atom-incidence and support counts.

The complete Pauli exponential coefficient majorant is
\(\exp(3l\rho_j/2)\). The determinant uses two nineteen-factor words,
which gives the precise exponent \(57(j+1)\rho_j=57/256\).
The geometric bound
\[
e^{57/256}-1\le57/199<1/2
\]
justifies the complete holomorphic square-root expansion with no
restriction to an Abelian direction. The Cauchy derivative budgets
include all scalar color coordinates and all atoms incident on a row.

## 2. Full inverse and spatial supports

The imported relative-action coercivity gives the gap \(2c_j\) on every
independent internal coordinate. The Neumann series uses the complete
Hessian and retains its whole inverse. At order \(n\), its range is
at most \(Rn\), and the row Euclidean norm is at most \(q_j^n\).
Cauchy–Schwarz over the full coordinate count gives equation (10).

With \(x=\sqrt{q_j}\), the exact scalar summation in equation (11) is
\[
\sum_{n=0}^{\infty}(2Rn+1)^2x^n
=\frac{4R^2x(1+x)}{(1-x)^3}
 +\frac{4Rx}{(1-x)^2}+\frac1{1-x}.
\]
The choice \(a_j=-\log q_j/(4R)\) pays the full connecting-path support.
The proof assigns an actual path to every cover displacement, before
periodization. It does not infer support locality from endpoint decay.

At a general flat center, the Hessian on the cover is the scalar spatial
matrix tensored with the three-color identity in parallel frames.
Returning to the original frames costs at most \(\sqrt3\) when summing
input colors within each spatial block. The number of such blocks is
at most the scalar-coordinate count divided by three. Thus these two
factors reproduce the same bound in (10).

This gives translation-covariant absolute support majorants even when
the actual flat-center coefficients depend on position. The final proof
uses these majorants before counting translated roots. That step was
made explicit during review. No color coefficient or winding is removed.

## 3. Complete coefficient fixed point

For the degree-\(n\) coefficient sum of a gradient row, the proof uses
\[
\binom{n+d_j}{d_j}\le(d_j+1)^n.
\]
Consequently the nonlinear gradient remainder is bounded by the
displayed geometric series in equation (13). The four radius conditions
in equation (14) give \(T_jr\le1/8\), a contraction constant at most
\(1/4\), and a zero-input image of radius at most
\(5M_j\widetilde B_j\delta/4\). Adding one quarter of the chosen ball's
radius still fits strictly inside that ball. This proves the fixed
point in the full supported coefficient algebra, not merely at real
pointwise arguments.

The atom substitutions and loss from anchored to rooted supports are
also complete. The latter uses
\[
|Y|e^{a_j|Y|}\le a_j^{-1}e^{2a_j|Y|},
\]
giving exactly the factor in equation (19). Volume never occurs in
these budgets; depth does.

## 4. Global compact minimum

The proof does not stop at a local stationary branch. I read the pinned
whole-fiber comparison in variational_constant_curvature.md, including
its relative plaquette action and arbitrary small terminal curvature.
The atomwise shift estimates in equations (16)–(18) supply explicit
constants for that comparison.

On the inner ball, the third-derivative Cauchy bound controls the shifted
second increment. Outside it, the local squared-coordinate norm has a
positive lower bound, and the global Lipschitz estimate remains valid
even when a mean quaternion vanishes. Incidence counting gives the
stated volume-independent error. Every compact point has principal
Pauli coordinates and is represented in the comparison about the small
stationary point.

The proof correctly keeps
\[
C_j=3408\cdot48j\,2706^{j-1}+54
\]
in this curved relative-action estimate. The newer linear-depth estimate
for the unshifted actual history cannot replace it here without a
separate curved comparison. After the final radius condition, the
second increment is at least \(c_j\|w\|_2^2/2\). This proves the global
minimum in the independent coordinates and, on restoring the gauge
orbit, the original full compact minimum.

## 5. Imported scalar rate and physical limits

The exact rate-theorem source is Git blob
40339a127425271ec99f3b4e462276c3a55aefd6 at
e27bc520247e9b16d5e4d74d503b0c3f41e6364c.
I fetched and read that immutable source. It includes mass zero in
the all-depth interval \([0,1]\), using its complete cap-box lower bound.
Its signed interval \(|m|\le1/2592\) is restricted to one step.
Equation (20) retains the repeated-contact and normalized Haar factors.

The exact reference replacement retains the scalar compensator
\((A_j-S_j^+)/g^2\) with the correct plus sign in the exponent.
The inherited scalar rate still permits logarithmic growth in the
unscaled density. It is not a small local physical-prefactor theorem.
The present analytic radius and support exponent depend on depth, and
the theorem does not assert analyticity on every rough compact chart.

## 6. Finite verification and milestone scope

The author executed the exact quaternion-jet program, and the coordinating
reviewer independently executed the same frozen script. Its full
side-three control includes 324 ordered paths, 486 plaquettes,
972 fine color coordinates and 12 terminal color coordinates.
Every path mean and plaquette word obeys its gauge-covariance identity
through degree four. The complete coefficients are
\[
0,\quad0,\quad
\frac{433513}{10368},\quad
-\frac{22459}{5971968},\quad
-\frac{162040733}{429981696}.
\]
The quadratic coefficient agrees with the separately computed complete
curl-square and mean-square expression. The program also verifies the
stated geometric summation and finite incidence counts.
This finite calculation is neither a minimizer computation nor a proof
of the analytic theorem's uniformity.

The new analytic result is accepted at the stated fixed-depth scope.
C15 additionally requires the actual full output, its critical physical
sources, and every next-input constant in the same construction.
Those conditions are not supplied by this reference theorem.
No milestone completion or score change is approved.
