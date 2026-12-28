# Independent review of the Ward insertion on a growing graph

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E07.2, 27 December 2026 UTC.

**Accept [Networks (1)–(4)](overlap_measured_networks_dec27.md)
under its cited hypotheses**, working-tree blob
**87fce4392b9473174e14d323c690590e144650d0**.
I checked all 25 local pins against main
**d183397cc627d42af73e3311c399e582060f92a0** and the November
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**.

Use the selected massless adjoint SU(2) Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, smooth collar,
trivial imposed center, zero angle, positive exponent, fixed
orientation, all saturations and the original vacuum denominator.
Keep the period and sufficiently late output level fixed.

## Joint outcomes

At a fixed argument of a window take the absolute sum over
its outcomes and color entries. On disjoint labels this sum
multiplies on tensor products, including when the supports
intersect. A repeated label gives zero. Taking the supremum
after the sum therefore suffices for the tree bounds. In
[Borel §1](overlap_spectrum_local_dec25.md) the union of held
non-tree arguments and its Jacobian are common to the outcomes.
The Borel tensor is fixed when the density is differentiated.
Sum the outcomes under that integral. The six derivatives still
use Gaussian degree at most twelve. Taylor differences in the
later steps use the same triangle inequality under the segment
integral. The estimates for flagged arguments are value estimates.

At most $y^b$ windows occur, with a bounded total number of
letters. At the radii of Networks §2 the initial cost before
the convergent hit series is at most
$$
 C\big(y^b e^{y^{P-2}}+M^C\big)e^{-y^P}.
$$
The number of outcomes is absent. After undoing the radii,
$K>P+b+5$ and $T=\exp(y^\tau)$ give (2) since
$b_s\le b_N=\lceil(\log y)^2\rceil$. One pays this only on
the separated joint entries and the exceptional remainder.
For the pure regular action, set the group source to zero
in the other factor in Release §3 and use linearity at the
fixed cut. The pointwise sum over the original readings then
costs one on each pure gauge window. Interlaced raw slots keep
their original signs and any contraction joining two labels
keeps both positions.

## Adjoints across the cut

The displayed [Operators (1)](overlap_occupied_words_dec24.md)
gives $X\Omega_+=0$ on the filled plus and empty minus slots.
The following prose in that source places the dagger on the
wrong ket operator. It is $\langle\Omega_+|X^\dagger=0$.
For a ket $v$, source variables $\eta$ and ordered slot labels
$i_1,\ldots,i_j$, commuting through the output word gives
$$
 \Phi(X^\dagger_{i_1}\cdots X^\dagger_{i_j}v;\eta)
 =\Phi(v;\eta)\,\eta_{i_j}\cdots\eta_{i_1}.
$$
A right multiplication pulls through the substitution to
$s$ with the actual column of $B_s$. There is no crossing
of the designated adjoints through the microscopic word.
Moving them through the degree-$k$ regular action after its
projected evaluation gives sign $(-1)^{jk}$ on the term
without a deletion. This term uses the ordered columns of
$B_{t,s}B_s=B_t$, so Retained (7) gives (3) before taking the
absolute integral in Mixed (2). The remaining parity is
that of $1+i$. The two powers in (4) are
$$
 1/2-7(1-p)/5=
 \begin{cases}
 -9/10 & p=0,\\
 1/2 & p=1 .
 \end{cases}
$$

For a deletion I checked the growing smoothing order in
[Bands (1)](overlap_schedule_bands_dec26.md). At step $l$
the $J_l-1$ centered boxes cost $(J_l-1)(L_l-1)/2$ input
spacings on each axis. Since $H_l=a_l/a$ and $H_N=1$,
$$
 \sum_{\substack{s<l\le N\\\mathrm{steps}}}
       (L_l-1)H_l = H_s-1 .
$$
The maximum displacement at $s$ from the centered parent
is at most $J_N(1-H_s^{-1})/2$, including the parent error.
Thus reaching the designated column requires either a
cover of at least $cT/b_s$ balls or a displaced end of
length at least $cT$. Reserve one extra exponent in
Release (2) and Block §3 respectively. For fixed $j$ the
assignment count is bounded by $(1+k)^j$, absorbed by
the geometric degree reserve. The resulting $e^{-cT/b_s}$
pays all fixed powers of $M$, including any missing
column gain. This uses the projection kernels in the
evaluation of the regular action. Release (7) pays the
descendants and the factor $(1+y^b)(1+T)^4$ in the
initial count fits the stated loss.

## Splitting and the output projection

On each use of Source §2 the designated columns retain
their first-step windows and dependence on the conditioned
data. Bound (3) alone suffices for the absolute truncation
errors. The fixed subdivisions of each nonaxial representative
leave an interior run since $C(1+y)^C a^{1/4}$ tends to zero.
Splitting the other runs at their ends and the periodic cut
gives a polynomial number of pieces. A shared interval has
one product, inverted on reversal. Each Haar replacement
leaves the original marginal on the other arguments.
All remaining short pieces together have polynomial length.

At fixed measured arguments, averaging a unit dual test over
the rotation of $A$ and the unitary output action gives an
invariant test of norm at most one. Every invariant test is
fixed. This proves the dual description of the projected
variation in §1. In this pairing the induced action of each
fine component rotation cancels on the output side. The
column transforms at its remaining fine end in the same real
adjoint representation as the specified slots. For every
partition of the component arguments the sum of the rotated
cell indicators is one at every rotation. The absolute
coefficient sum after integrating the tensor is consequently
at most $C^{i'+j'}$. Independent rotations use disjoint site
sets even for overlapping covering windows.

Project first on the output. Every simple rectangular test
then factors through finite component partitions with a
retained test on $A$. The uniform outcome bound applies to
their common refinement. At each cutoff the finite variation
measure admits approximation of measurable sets by this
rectangle algebra in the measure of the symmetric difference.
The same bound thus holds on the full joint Borel space.
Restoring the independent Haar factors and applying the
common composition preserve the estimate.

I checked 1,360 ordered exterior substitutions, 7,992 projected
commutations including 84 with a nonzero deletion correction,
1,554 scheduled support bounds and 29,160 periodic splits.
In 256 finite quaternion-group examples the component averages
agreed after the auxiliary projection. In 228 the unprojected
arrays differed. These checks supplement the argument.
Acceptance concerns the projected variation and the specified
window estimate. Unrestricted auxiliary tests on the measured
graph, all of E07.2 and a spectral gap do not follow.

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee, formal verification or
scoring authority.
