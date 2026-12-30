# The plane and the moving scalar in reflection positivity

For question 5 see [the leaf questions note, §2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcf6594987d233ba3bfb9fc282cc02cb7fc7acb6/n1/research/leaf_questions_20261230/README.md#L64-L82),
[Reflection, §1 (1)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcf6594987d233ba3bfb9fc282cc02cb7fc7acb6/n1/research/overlap_adjoint_20261205/overlap_schedule_reflection_dec26.md),
[Translations, §§2–4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcf6594987d233ba3bfb9fc282cc02cb7fc7acb6/n1/research/overlap_adjoint_20261205/overlap_schedule_translations_dec26.md)
and [Operators, §2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/dcf6594987d233ba3bfb9fc282cc02cb7fc7acb6/n1/research/overlap_adjoint_20261205/overlap_schedule_operators_dec26.md).
The formal target is [B4](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Bounds.lean#L759-L772).
For each fixed finite list of upper-half words and
fixed complex coefficients the quadratic reading
must approach the **nonnegative real ray**, with
the complex error tending to zero. No positivity of
the finite-cutoff overlap action is assumed or obtained.

## Transfer of the plane

For all sufficiently large fixed periods assume the
following three conditions, collected as
[`FixedReflection`](Plane.lean). Also require
linearity of the subtraction in each profile.

* [`BoxControl`](BoxControl.lean) gives a bound for
  each ordered list of labels and each positive
  interior and separation margin. After some cutoff
  all such words have absolute value bounded by
  $B\prod_j p_r(f_j)$, where $p_r$ is the maximum
  over unweighted derivatives up to order $r$. The
  constants and the cutoff may depend on the period,
  labels and margin. The bound is uniform in the
  profiles at this fixed period.
* [`Lifted`](Lifted.lean) realizes the reading by a
  functional $Z_N$ on test words, equal to it in the
  interior and invariant under simultaneous translations
  by $a_N\mathbb Z^4$ on the lift. Both are tail
  identities for each fixed label list, with the
  interior threshold also allowed to depend on the
  margin. Constructing this lift includes accounting
  for the boundary signs of the fields. A translation
  rule only on the coarse grid for interior tests
  would leave a gap here.
* [`LinkForm`](Quadratic.lean) is the asymptotic
  positive quadratic form for $Z_N$ with the *whole*
  reflected and unreflected word translated by
  $v=(a_0/2)e_\mu$. [Half](Half.lean) verifies the
  two-sided interior and separation conditions before
  shifting. The reflection in the word reverses its
  order as in the pinned definition.

Write $q_\mu=\lfloor v_\mu/a_N\rfloor$ componentwise,
$h=v-a_Nq$. Then $\|h\|\le 2a_N$ in dimension four.
[Mesh](Mesh.lean) uses the floor also for negative
translations. The lift identifies the reading after
the large shift with the one at the small remainder.
When $\|h\|\le\delta/4$, original profiles, shifted
profiles and differences used one slot at a time keep
margin $\delta/2$. This comparison avoids needing the
whole shifted word to stay inside the original box.

[Translate](Translate.lean) bounds each derivative of
the profile increment by the next derivative bound
times $\|h\|$. With [Perturb](Perturb.lean) and
[Increment](Increment.lean), ordered telescoping gives

$$
 |W(w+h)-W(w)|
 \le B\,|w|\,\|h\|\prod_{p\in w}p_{r+1}(f_p).
$$

See [Telescoping](Telescoping.lean) and
[`lifted_compare`](Lifted.lean). Each fixed entry of
the quadratic form therefore changes by $o(1)$.
The finite sum gives [`reflection_of_link`](Plane.lean).
The argument needs neither exact half-cell translations
nor entrywise convergence of the original quadratic
readings.

## Before the link-plane estimate

A second route starts from [`OriginalReflection`](LinkTransfer.lean).
Replace the last bullet by `BeforeLink`. For each
direction and margin it gives an initial word
functional $K_N$, a scalar change $e_N$ and four inputs.

1. The reflected matrices for $K_N$ satisfy the
   fixed-coefficient positivity test.
2. Every entry for fixed upper-half words is eventually
   bounded.
3. For each upper-half mark $p$, $e_N(p)$ is eventually
   bounded and $e_N(\Theta p)-\overline{e_N(p)}\to0$.
4. After expanding the change of scalar, the reflected
   entries agree up to $o(1)$ with the translated
   readings on the lift.

This formulation allows an initial subtraction adapted
to a link plane to differ from the scalar used for
translations. The last input is a comparison of fixed
words. It requires checking the scalar and seam
conventions in the underlying construction.

[Masks](Masks.lean) expands a word using subsets of
**positions**, with a factor $-e_N(p)$ for each
deletion. Thus two equal marks at different positions
still give separate terms. On the reversed reflected
word the masks reverse with the order.
[ReflectedRows](ReflectedRows.lean) proves that the
left coefficient differs by $o(1)$ from the conjugate
of its right partner. [PositiveFamily](PositiveFamily.lean)
and [BlockForm](BlockForm.lean) express the changed
quadratic reading as a finite matrix on the family
of all retained subwords.

It remains to test positivity on coefficients moving
with $N$. [MovingGram](MovingGram.lean) proves this
for arbitrary finite matrices $A_N$ with eventually
bounded entries, bounded vectors $x_N$ and rows
$y_N-\overline{x_N}\to0$. From any subsequence take a
common further subsequence on which the matrix and
vector converge. The moving form has the same limit
as the one using the fixed limiting vector. Apply
fixed-coefficient positivity and the
[subsequence criterion](Subseq.lean). No convergence
of the initial scalar sequence is needed.

The entry condition matters. With
$A_N=\left(\begin{smallmatrix}1&2N\\2N&N^2\end{smallmatrix}\right)$
each fixed vector has eventually nonnegative
quadratic reading. The bounded vector $(1,-2/N)$
has reading $-3$ for every $N>0$. This is one of the
[exact checks](check_exact.py).

## At the true mean

[`reflection_mean`](Recenter.lean) uses coordinate
B4 and `BoxControl` for $D$ to prove coordinate B4
for $D.\mathrm{mean}$. The shift is the old
one-point reading. The reflection of that shift is
controlled by the pinned consequence of positivity
on a singleton and the empty word. The expansion
is exact, including the zero-vacuum branch as in
[scalar changes](scalar.md).

Finally [`mean_bounds`](CommonBounds.lean) takes
`OneMap.Renorm`, the grid, raw seam translations,
`OriginalReflection`, and B6, many fields and the
mean-to-mean B7 in the exact mean convention. It
returns all [`BoundsLeaves`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_dag_20261229/LatticeDag/Root.lean#L44-L49)
and `ManyFields` in the chosen convention, together
with B4 at the exact mean. This is an implication
between estimates. Proving the initial positive
form, the fixed-period bounds, and the lift for the
physical ensemble remains necessary.
