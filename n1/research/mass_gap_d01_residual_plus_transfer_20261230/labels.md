# The first two nonzero weights

Use the conventions of [Fields](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_statement_20261229/LatticeGap/Fields.lean#L48-L66).
Weight is twice physical dimension. A raw word has an
**order**. In particular a dimension-three stencil lives
in a free algebra before taking its class. Constants are
excluded from `rawDim`. The vacuum subtraction belongs
outside that space.

## A concrete test of the classical quotient

1. [Averaging](Averaging.lean) sums the identity and the
   three color half-turns. This gives four times any
   invariant polynomial. It gives zero on a singleton,
   even a differentiated letter. Every letter has weight
   at least three. Through weight six the only possible
   surviving words consist of two undifferentiated
   gluinos. In particular `polyDim 5 = ⊥` by
   [`low_zero`](Replacement.lean).
2. Set the connection to zero and the four-by-three
   matrix of gluinos equal to twelve distinct exterior
   generators, constant on space. This is a free smooth
   test, called [`frozen`](Exterior.lean). For two
   invariant polynomials through weight six, equality on
   this one test is equivalent to equality in the full
   classical quotient. Indeed each smooth evaluation
   factors on these polynomials through the exterior
   algebra by sending each generator to the prescribed
   odd value. See [Free](Free.lean).
3. At finite cutoff the ordered observable algebra need
   not be exterior. [Replacement](Replacement.lean)
   proves the corresponding factorization **after**
   quotienting by `Exchange.null`. The proof needs
   two-sidedness, and square zero there for each linear
   combination of the twelve odd letters. The result at
   each link configuration and site holds between any
   prefix and suffix under the ordinary expectation.
   Consequently smearing and subtracting the exact mean
   preserve the replacement. There is no step commuting
   a bare letter through another one in the raw algebra.

These arguments concern the specified
[ordinary observable](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_statement_20261229/LatticeGap/Xi/Nodes.lean#L211) and its
ordered reading. Changing the lattice prescription of a
contact term requires checking the replacement for the
new prescription.

## Six independent singlets

Write $s_{\alpha\beta}=\sum_c\psi_{\alpha c}\psi_{\beta c}$.
Add to the four color rotations their images under the
two nontrivial powers of the cyclic color permutation.
The twelve-term sum on a two-letter word is zero for
different colors and $4s_{\alpha\beta}$ for equal colors.
It multiplies invariants by twelve. Conversely the singlet
is invariant. Thus [ColorSum](ColorSum.lean) proves
equality of the raw invariant space with the span of
the **sixteen** ordered stencils. Passing to the
classical quotient antisymmetrizes the spins.
[Spin](Spin.lean) proves spanning by $\alpha<\beta$.
[SpinProbes](SpinProbes.lean) turns on just two spins in
one color, with independent constant exterior generators.
The resulting evaluation is nonzero on that ordered
pair and zero on the other five. Hence
[`spinBasis`](Six.lean) is a basis, and

$$
  \dim_{\mathbb C} T=6,\qquad T=\mathrm{Label.dim}\ 6
  \quad(\text{Lean } \mathtt{Third}).
$$

These six algebraic tests account for the rank. The
[six physical readings](tests.md) require a separate
argument using the short-distance limit.

With zero-based indices [Signs](Signs.lean) checks

$$
  \mathrm{plusRaw}=\tfrac12(s_{10}-s_{01}),\qquad
  \mathrm{plusName}=-[s_{01}]\ne0.
$$

By [the dimension rule](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_statement_20261229/LatticeGap/Limit.lean#L69-L77) a
nonempty profile derivative for $V\in T$ would have a
coefficient of weight at most four. Thus it vanishes.
[DegreeThree](DegreeThree.lean) takes the class of the
only possible coefficient, the one at the empty
multi-index, to define the endomorphism $L_{iN}$ of
$T$ called `leading`. The [target](Target.lean) is
$Z_{iN}\mathrm{plusName}$. These operations allow
kernels in the coefficient maps.

## Weight seven

A singleton still averages to zero and no three letters
can occur. Each letter of a surviving pair now has weight
at most four. Besides the undifferentiated gluino we need
the curvature at the origin. For *any* smooth test take
its constant gluinos at the origin and set

$$
 A'_\nu(x)=\tfrac12\sum_\mu x_\mu F_{\mu\nu}(0).
$$

[Potential](Potential.lean) handles real color components
and their complex embedding. Antisymmetry gives radial
gauge. The linear potential has constant first derivatives,
so the free Maxwell equation holds. At the origin the
connection itself vanishes and its antisymmetric derivative
reproduces the given curvature, including any original
commutator contribution. The constant gluinos obey the
free Dirac equation. [Jets](Jets.lean) verifies each
identity for this smooth test. Applying the four-term
sum before evaluation therefore gives equality on every
invariant through weight seven.

It follows in [Seven](Seven.lean) that
$\mathrm{freeNull}\cap\mathrm{Label.dim}\ 7=0$.
In the [field-equation rank comparison](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/99e6d7ae646e67eaa47b7527776f901be300a7b6/n1/research/lattice_gap_statement_20261229/LatticeGap/Limit.lean#L176-L181)
the free side has dimension zero through this weight,
whatever the proposed interacting null space. At weight
eight, pairs can contain a differentiated gluino. The
constant-spin test no longer gives this conclusion.
