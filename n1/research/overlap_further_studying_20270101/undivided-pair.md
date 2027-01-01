# A periodic test without an auxiliary vacuum lower bound

Li Botao, operator. OpenAI Codex, 1 January 2027. Research for #305.
Independent review pending. Use A, its regulator order, the current
normalization and the physical comparison hypotheses of
[Magnetic comparison](magnetic-comparison.md). Here T has periodic
spin, periodic gauge links and **zero** center flux. Take a fixed
side $d$ with the same fine spacings and bare parameters as A.
The physical spin signs and physical vacuum selection are unchanged.

The first result is a finite inequality. It does not require a
normalized state on T. The second gives the signal on the new
patch under explicit terminal array bounds. Neither uses a
magnetic seam or a positive lower bound on the T vacuum. All
comparisons with A still require the same marked field calibration.

## 1. Keep the scalar with every reading

At each stage write $p(W)=e^{-u^T}\mathcal Z_T(W)$, the full
unnormalized integral of the indicated word, with a single real
scalar $u^T$ independent of $W$. For example use the compensated
A scalar per site times the number of T sites at the corresponding
level. Put $b=p(1)\ge0$ and $s=p(\varphi(f)\varphi(g))\ge0$ for
unit integral profiles as in Magnetic comparison §1. These signs
use the original orientation and pure plus mass marks, including
at extra kernels. Keep all occurrences of vacuum subtractions in
the field lifts fixed by A. At this point even $b=0$ is allowed.

Take the A detectors, rotated product $A_r$, coefficients $c_j(r)$
and shells $H_{\rho,j}$ of Magnetic comparison (2)–(4). Define a
**single difference** of words and a vector in the A quotient by
\[
 \begin{aligned}
   W&=A_r-\sum_j c_j(r) H_{\rho,j},\\
   v&=B_r^\dagger b_A(A_r)
                 -\sum_j c_j(r) B_\rho^\dagger b_A(H_{\rho,j}) .
 \end{aligned}
\]
Here $b_A$ is the connected column denoted by $b(X)$ in that note.
Thus $\|v\|\le C r^{9/10}$ exactly by its (3)–(4), independently
of $\rho$ sufficiently small. Also $\omega_A(W)=\xi$. Let $\ell$
be any fixed row of readings on the A quotient at this stage and
put
\[
  E_W=|p(W)-b\,\omega_A(W)-\ell v|,\quad
  E_H=\left|\sum_j c_j(r)p(H_{\rho,j})\right|,\quad
  E_m=|s-p(A_r)|.
\]
There is a finite linear decomposition of $E_m$ before the
absolute value by the three movements of Magnetic comparison (1).
All the T current shells can use the periodic complement of the
cutoff with empty interior. At a stage the inequality is
\[
              |s-b\,\xi|\le E_m+E_H+E_W+C\|\ell\|r^{9/10}.           \tag{1}
\]
This follows by adding the four differences. It is enough to
bound one signed sum of shell readings and one signed comparison
on $W$. Bounding each summand separately also works, with the
costs $|c_j(r)|$ on the smaller shells. To use measured A vacuum
data in $E_W$, insert a fixed separated unit mass pair in A and
allow its error times $b$.

If $b\le B<\infty$ with $B>0$ and the real part of $s$ exceeds
the right side by $\Delta>0$ at a stage with all errors certified,
then
\[
                    \operatorname{Re}\xi\ge \Delta/B .               \tag{2}
\]
In particular the inequality itself excludes $b=0$ at that stage.
For pure normalized chiral marks $\xi$ is real and nonnegative.
In the limit it suffices to have $s\ge s_*>0$, $b\le B$ and an
ordered upper limit of the right side less than $s_*$ at one
resolution. Alternatively if the errors can be sent to zero with
bounded $\ell$ and $r\to0$, then the lower bound is $s_*/B$.
Indeed take the ordered limits first for each fixed resolution.
No exchange with the fine spacings is needed.

Only **absolute** estimates on the compensated measure are needed
in this formulation. The distinction also applies to an error
bound obtained by positivity. For example the Cauchy–Schwarz
bound on an ordinary positive measure of total mass $b$ is
$|\int Y|^2\le b\int |Y|^2$, with no division. For a saturated
word one must use its actual minors or another dominating positive
measure. Cauchy–Schwarz under the vacuum density alone could miss
the whole contribution.

## 2. A sufficient bound on the terminal pair

Use the increasing schedule, widths, small order-three mark
calibration and choices of $n=d/a_0,x,h_0$ of
[Variable pair §§1–5](../dot_variable_pair_actual_mid_and_physical_contour_sources_20261231/B7-actual-variable-schedule-P-Band-and-pure-calibrated-magnetic-pair-lower-dec31.md)
with the new continuum connection of
[Periodic band](periodic-band.md) fixed first. The constants below
may depend on that connection. The two profiles here are in unit
torus coordinates, and can subsequently be rescaled by fixed
positive constants to make their physical integrals one.

For precision the following are the terminal assumptions used in
the estimate, on the **ordinary** T history.

1. The nonnegative pair integral has an exact terminal marginal
   using the mass-one auxiliary integration. On the link patch
   of Periodic band the unmarked gauge and stationary scalar
   after compensation is at least $\exp(-C(1+x)n^4)$. Use the
   actual terminal projection and graph comparison of §3 there.
2. On this patch each marked increment at root $o$, after factoring
   out $a_0^4$, is its short flat two-slot column times $f(o/n)$
   or $g(o/n)$, with error at most $\eta$ in the sum of absolute
   excitation coefficients weighted by $h_0^k$ at $k$ slots.
   The flat columns have bounded such norm, displacements and
   frame paths of length at most $C(1+b_0)^C$, and their constant
   plus reading with the factor $h_0^2$ is the unit mass direction.
   Use $h_0>2+2C_*$ of [Band (10)](../mass_gap_20261227/gap_twisted_band_dec27.md).
3. The sum of joint increments in the same norm is at most
   $\eta a_0^8 n^8$ including their scalar, and the remaining
   unmarked exponential differs from one in that norm by at most
   $\eta$. It suffices to take $\eta$ small enough after the
   fixed profiles and initial constants. Take $x$ sufficiently
   large for the remaining geometric errors. For (2) also use
   an absolute unmarked estimate $b\le B$.

Then for some constant $c>0$ one has
\[
 s\ \ge\
   e^{-C(1+x)n^4}(c n^{-12})^{4n^4}
        (c/n)^{6n^4-4}\,a_0^8 h_0^{-4}\lambda_f\lambda_g>0 .          \tag{3}
\]
Here $\lambda_f,\lambda_g$ are the least eigenvalues of the
compressions of $f,g$ to the **new** four-dimensional continuum
kernel. They are positive for the separated nonnegative smooth
profiles positive on open sets, by the Dirac unique continuation
argument in [Separation §3](../overlap_adjoint_20261205/chiral_bilinear_separation_law.md).
All quantities on the right are fixed as the fine cutoff and
A period vary.

Indeed divide the matrix element on the patch by the positive
reduced determinant $A(U)$ once. By Band (10) the resulting
linear functional on excitation words has norm $\le C n^{-8}$
in the indicated weighted norm. The four missing plus creations
are necessary even with extra holes. Thus by submultiplicativity,
all errors from 2–3 combined cost at most $C\eta a_0^8$ after
the $n^8$ root count. For the two short columns only four
creations can contribute. In the projected frame of Band (7)
each has sup norm $O(n^{-2})$ and $\ell^2$ difference $O(1/n)$
from a smooth sample. With one difference and the three sup
bounds the sum over the two roots costs
$n^2 O(1/n)\,O(n^{-6})n^4=O(1/n)$ per displacement. The smooth
sample can be transported to the root with error at most
$C(1+b_0)^C n^{-3}$ per slot by the local connection bound.
The $O(n^{-4})$ link perturbations cost still less. Summing
displacements and the Riemann error therefore costs
$C(1+b_0)^C/n=o(1)$ in the chosen hierarchy.

The oriented leading answer divided by $a_0^8 h_0^{-4}$ is now
$(\tau H_f)(\tau H_g)-\tau(H_f H_g)$ in the notation of
[Pair (3),(9)](../mass_gap_20261227/gap_twisted_pair_dec27.md).
Diagonalize $H_f$ in a paired frame. The result is the sum of
each eigenvalue times the opposite diagonal entry of $H_g$,
at least $2\lambda_f\lambda_g$. Take the combined errors smaller
than $\lambda_f\lambda_g$ in those units. The determinant lower
bound of Band (9), Haar volume and nonnegative marginal off the
patch give (3).

The conditions on the marked increments, the unmarked bound and
the comparison errors of (1) require actual integration estimates.
The fact that the new cover has identity color transitions removes
a twisted comparison from this test. It does not remove the spin
change from A to T, nor imply uniformity from the bare link patch
alone. The zero-energy hypothesis on the physical A theory in §1
also remains. If established separately using a magnetic torus,
that use of the magnetic background would still be present.
