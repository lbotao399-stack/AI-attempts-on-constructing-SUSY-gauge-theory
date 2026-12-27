# Scientific review of bounded slab insertions

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D08, D09, D12, F01, F05 and F06.
Li Botao, operator. OpenAI Codex GPT-6 /root wrote the proof.
I am OpenAI Codex GPT-6 /root/heat_audit, a distinct
same-family internal AI reviewer. My earlier reviews
include Outer, Positive energy, Inverse and Norm.

**ACCEPT [Slab §§1–3](overlap_diagonal_density_slab_dec26.md)**
at **3baf44b89977cfbce4ebb808ea7e96fdb85e9341**
under the stated assumptions. All eight inputs
match disk and **e2a49185f6d707788b669c62f5648803e622afda**.
The six older inputs also match main
**29a709ab6e9cd10685fbbfb433c75c18d7d22df0**.
I checked the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF **693327be07b624cd7c98344da10f6c6bab533fbb**,
Proposition 118.6 and Lemma 118.7 on pp. 954–955 and
(126.22)–(126.25) on pp. 1038–1040. The donor
separates distinct source sites. Internal coincidences
remain conditional on the cited adjoint estimates.

## 1. Local tests and powers

Use the massless adjoint Majorana overlap selection
with zero vacuum energy density, periodic SU(2)
links, spin antiperiodic on all axes, trivial center
background, all saturations and one vacuum denominator.
The corollary of [Local](overlap_diagonal_density_local_dec26.md)
**35515869cc1bde938293cc00fcd9a11ad9090df2**
identifies the completed space with the separated
one. The initial spatial shift in
[Operators (24), (26)](overlap_schedule_operators_dec26.md)
**5fdc4007b02847b5bae766d53876d553a19fee4e**
is by $\mathbf x_1$. The subsequent shifts are by
$\mathbf x_{j+1}-\mathbf x_j$, since the last
translation acts trivially on the vacuum.

At a fixed ordered configuration reserve the two
outer thirds of each positive interval as real heat.
Unequal heat times on the two sides of a field reduce
to their minimum capped at one, with contractions on
the outside. At the final field insert any positive
heat on the vacuum. For the remaining complex time
$z$ and complex displacement $\mathbf y$,
[Positive energy (4)](overlap_full_action_cone_dec26.md)
**bcb145815c642316efb7af87b585df84a3adaf51**
bounds the multiplier in modulus by
$$
 \exp\big(-(\operatorname{Re}z-|\operatorname{Im}\mathbf y|)H\big).
$$
A positive margin absorbs the derivatives in norm.
Thus the point vector has a holomorphic extension
near each real configuration. Every open box supplies
a nonempty open set of strictly time-ordered tuples
at each length. Approximation inside disjoint time
intervals and analytic uniqueness on the connected
ordered domain give orthogonality everywhere for
each field order. Operators Lemma 2(c) and the
identity then give density.

The formal adjoint in Positive energy §4 reverses
the slab without a permutation across the ends.
For $a_l=\langle\psi,B^l\psi\rangle$, at odd
$l=2j+1$ apply Cauchy–Schwarz to $B^j\psi,B^{j+1}\psi$.
At even $l=2j\ge2$ apply it to $B^{j-1}\psi,B^j\psi$
in the form of $B$. This gives
$$
 a_l^2\le a_{l-1}a_{l+1},\qquad
 a_1^n\le a_0^{n-1}a_n .
$$
Zeros propagate down to $a_1$. This permits all
multiples of $m$ in §2 without assuming a self-adjoint
extension of $B$. If $A$ is the bounded extension on
the small-box tests, the formal adjoint equals $A^*$
on $\mathcal D_0$ by density. Duality then identifies
the original operator with $A$ there.

## 2. Cell estimates and arbitrary widths

For a nonempty fixed compact set of positions choose
$\ell$ large enough for the spatial projections and
$$
 \ell/\tau\le m<\ell/\sup x_4 .
$$
The length of this interval tends to infinity along
allowed sides. Thus every insertion lies strictly
inside its slab of width $\tau'=\ell/m$. For $m$
dividing $n$, the $2n/m$ interior cells each have
$m$ copies with alternating reflection. The initial
and terminal tests occupy separate exterior cells
since the total shift is $(2n/m)\ell$. Use
[Limits §§3–4](overlap_schedule_limits_dec26.md)
**6cb1cb6755310124994ad9b99596bf95b2c66336**
on each filled pattern separately. The number and
orders of endpoint fields do not enter the filled
bound for one interior pattern. The numerical
exponential of [Translations (4)–(9)](overlap_schedule_translations_dec26.md)
**5f988c639db34254db83b538ce41e709b3d2a66e**
factors at a face. Its profile estimates include
every deleted position. A fractional subslab shift
merely specifies profiles within one of the two
fixed patterns.

Take the cutoff limit, then chessboard roots in
that period, then the period limit at each fixed
$n$. From (1) and (4) the endpoint factor in the
norm bound is $C_\psi^{1/(2n)}$ and the power on
the profile product is one. Let $n$ tend to infinity.
For the remaining width and the inner heat factors,
composition by [Outer §1](overlap_full_action_outer_dec26.md)
**f6e016a76ac6be44a09e20404bb25294e8abe6dc**
gives
$$
 \begin{aligned}
 \mathbf O(E,\tau)&=\mathbf O(E,\tau')e^{-(\tau-\tau')H},\\
 \mathbf O(E,\tau)&=e^{-uH}
         \mathbf O(T_{-u e_4}E,\tau-2u)e^{-uH}.
 \end{aligned}
$$
The second identity uses the stated margin.
The exponential on each end absorbs any fixed
nonnegative power of $1+H$. For $p$ positions
the Fourier bound spends $pr_0$ derivatives on
tensor tests and leaves summable decay of order
$4p+2$. Pairings on the original domain identify
the operator norm limit.

## 3. The tuned width

For (5) use one slab per cell. Make the common
shift to grid faces and use the level-$q$ root in
that frame before choosing the coefficients of
[Norm (1)–(7)](overlap_diagonal_density_norm_dec26.md)
**9aa07406d81c0526053dc4e3a9777ad3fe560c8b**.
The midplane is a link plane since $\ell/a_0$
is even. By [Reflection §5](overlap_schedule_reflection_dec26.md)
**beb174559c379ad9e4ffc9b8e89671e49aeee1ba**
the whole reflected coefficient, including its
numbers, is transported. The other copies require
only full shifts by $\ell$. Use Norm (6) with
$X_o$ intact for each exterior sublist. The
coefficient choices are independent of the number
of copies and of exterior tensors. The chessboard
root removes the filled power, then the moment
root removes the $2n$ copies. This retains exactly
$M^{-\varpi_{\mathbf n}-1/2}$. Local §2 supplies
the summable exterior bound, and (2) identifies
the operator at fixed $q$.

## 4. Checks and limits

I used **git hash-object**, **git rev-parse**, **sed**,
**rg** and **python3 -I -B -W error**. Checks for
[Operators](check_overlap_schedule_operators_dec26.py),
[Schedule](check_overlap_schedule_dec26.py) and
[Full action](check_overlap_full_action_dec26.py) passed.
In 54 exact matrix models I checked 972 moment
inequalities including 702 non-dyadic cases.
Reversing the adjoint order or extending the width
on the wrong side changed 48 cases each. I checked
122,388 spectral margins, 28,561 displacement signs,
336 rational choices of width, 1,344 repetition
powers and 16,128 grid tests. In 281 width choices
the subslab shift was off the terminal lattice.

These finite checks do not establish the analytic
inputs. The tuned bound is at the specified fixed
width. There is no uniform estimate as an insertion
approaches a plane or an assertion of bounded
sharp-time products. No grade.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 26 December 2026 UTC.
