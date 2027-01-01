# Bare presentations, full cutoffs and separated words

Use [BareLabels](../target_reconstruction_20261230/TargetReconstruction/Statements/BareLabels.lean)
and [OneInputs](../target_reconstruction_20261230/TargetReconstruction/Statements/OneInputs.lean)
literally. Throughout, the cutoffs, periods, sizes, couplings, mixing maps
and target matrices belong to one family. There is no change of measure in
the argument.

## 1. The common quotient

For any presentation let
\(q_X(u,v)=X.b(u)+\iota(v)\). This linear map is onto by `IsBare.labels`.
Its kernel is \(K\times\{0\}\), where \(K\) consists of inputs with both
bilinear entries zero and symmetric strength entries. For two presentations
the quotient isomorphisms therefore give the unique complex linear
equivalence \(F\) with \(Fq_X=q_Y\). The reverse construction is its inverse.

The labeled right angles intertwine under \(F\). Indeed, one integer
matrix represents the given spin pair and the same pulled links can be
used on both sides. Likewise one reflected bare polynomial works on both
sides by the bare adjoint theorem. Extend from the two kinds of summands by
additivity. For the kernel law of the continuum projection it suffices
that every group element acts either by a turn or by its composition with
the specified reflection. This supplies a matching *action* in the other
presentation even if the two groups have different kernels of action.

At lattice site \(x\) the target part of the summand has value
\(\sum_l u_l\sum_k Z_{lk}\,\mathrm{latticeField}_k(x,U)\).
The other part is \(\mathrm{bareField}(x,U,\mathrm{mix}(v))\).
Thus the site evaluations are exactly equal after \(F\), including the
parity image. Multiply the wrapped sums in the original order and take
one expectation. Relabeling now preserves the value of the whole word.
Support restrictions only use the tests. Reflection of a reversed list
works because mapping commutes with reversal, the tests stay fixed, and
the reflected label maps to the reflected label.

See [Labels](TargetBareTransport/Labels.lean),
[Symmetry](TargetBareTransport/Symmetry.lean),
[Value](TargetBareTransport/Value.lean) and
[Mirror](TargetBareTransport/Mirror.lean).

## 2. No diagonalization over presentations

For each period pull the auxiliary observable in the comparison back
along the inverse equivalence. Leave its coupling, truncation parameters,
finite list of tests and error quantifiers unchanged. For the cutoff
and period limits precompose the corresponding word functionals. The
indices \(\varphi,\psi\) are identical, as is the selected subsequence
for the energy. At a nonpositive selected limit use the same continuum
data, replacing the projection by \(\pi F^{-1}\). Surjectivity,
invariance of the kernel, faithfulness on the designated target and the
word identity follow from §1. All physical witnesses in the original
`LimitData` are reused. This is why a single proof of the energy clause
suffices even when its output depends on the ordered limits.

See [Limits](TargetBareTransport/Limits.lean),
[LimitData](TargetBareTransport/LimitData.lean) and
[Energy](TargetBareTransport/Energy.lean).

## 3. Recovering the full cutoff limit of a defect

For fixed \(m\) insert \((u,-\mathrm{ref}(u))\) at one position in a
separated word of mixed inputs. Require that its full lattice value tend
to zero as \(n\to\infty\). This condition implies `NullReference` by
restriction to each convergent subsequence and injectivity of the limit.
In this direction no boundedness is needed.

For the converse assume the original boundedness, positive periods and
the cutoff condition. If the slot limit fails, extract a strictly
increasing sequence on which the magnitude stays above one fixed
positive tolerance. Apply the upstream cutoff extraction theorem on
this sequence, at all periods and for all allowed tests. The extracted
subsequence has a simultaneous `CutoffLimit`. The original
`NullReference` makes the chosen defect zero in that limit, contradicting
the tolerance. This extraction uses neither a period limit nor a
reflection-positivity estimate. Surjectivity supplies arbitrary lifts of
the other slots. No estimate is required uniformly in the choice of lift.

See [Subsequence](TargetBareTransport/Subsequence.lean),
[Defect](TargetBareTransport/Defect.lean),
[Physical](TargetBareTransport/Physical.lean) and
[OneSlot](TargetBareTransport/OneSlot.lean).

## 4. Replacement at the level of whole words

Use the section of \(q_X\) only to write a fixed word in mixed inputs.
Replace its entries successively by the bare polynomials
\(\mathrm{ref}(u)+v\). The difference in each step is a single
marked slot with some preceding entries already replaced. The test
supports have not changed. Finite telescoping gives convergence of the
difference of the two word values. It requires linearity in the input
of a slot, with the other slots fixed, on the actual separated lattice
word. The same statement would not follow by multiplying an integrated
one-point error by an unbounded spectator.

It follows that a bound on each fixed separated bare word and the marked
limits imply boundedness of all the mixed words. Restriction to the bare
summands proves the reverse bound. Similarly, a simultaneous limit of
the bare words along a given cutoff subsequence lifts to a simultaneous
limit of mixed words along that very subsequence. For a given finite set
of labels take its image under replacement, then use the many-source
estimate on that finite set. This preserves the original interval of
separations, the box, all lengths and the same three constants. In the
reverse direction use the finite image under the bare inclusion. This
last argument is made on limits, so no uniform telescoping error over
all lengths is assumed.

See [Telescope](TargetBareTransport/Telescope.lean),
[FiniteBound](TargetBareTransport/FiniteBound.lean),
[BareLimits](TargetBareTransport/BareLimits.lean) and
[Many](TargetBareTransport/Many.lean).

## 5. When do the 26 directions suffice?

Let \(P\) act identically on the two bilinears and by
\((u_{ij\alpha}-u_{ji\alpha})/2\) on a strength entry. It is a projection
with kernel \(K\) and commutes with each labeled turn. Its correction to
the input is invisible to \(X.b\). If the reference can be chosen, use
\(\mathrm{ref}\circ P\). A slot satisfying the old limit still satisfies
the new one by testing the old assertion at \(Pu\). For the converse
use the two bilinears and the 24 strength directions from six ordered
pairs with four spin components, counted as \(6\cdot4\). The coefficients are the two
bilinear entries and the six differences for each spin. The slot
identity is exact before taking the limit. Separation of the torus
tests supplies ordinary separation by choosing the zero translate.
The finite sum therefore gives the desired limit with arbitrary mixed
spectators. If the chosen reference has a nonzero value on \(K\), the
projection can change that reference. The fixed-reference theorem
accordingly retains the general slot condition.

See [Faces](TargetBareTransport/Faces.lean),
[FaceTurn](TargetBareTransport/FaceTurn.lean),
[Ordered](TargetBareTransport/Ordered.lean),
[ProbeLimit](TargetBareTransport/ProbeLimit.lean) and
[Fixed](TargetBareTransport/Fixed.lean).
