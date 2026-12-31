# Testing the signed sequence on separated products

The finite signed correlations are finite sums of evaluations of a
joint test. A test of $k$ variables may couple all $k$ positions. The
following reductions concern convergence or boundedness of the **same
entire sequence**. They do not assume reflection positivity, a limiting
sector, a rate, or a uniform estimate on the total variation of a signed
measure.

A separated product is $\prod_i f_i(x_i)$ with each $f_i$ smooth and
compactly supported, and one strictly positive time gap valid on the
rectangle of the closed supports. The empty product is included. Times
decrease from left to right in the target convention.

| Question | Sufficient and necessary tests |
|---|---|
| Pointwise boundedness on every compact ordered test | Pointwise boundedness on every separated product. The bound may depend on the product. See [products_bounded](ChargeLimit/ProductSequence.lean) |
| With the stated scaling and parity, convergence on every compact ordered test | Cauchy on every separated product, with no extra bound. See [products_converge](ChargeLimit/ProductSequence.lean) |
| The same question on a fixed countable family | Cauchy on the chosen products plus a uniform jet estimate on those same products in each panel. See [piece_convergence](ChargeLimit/PacketSamples.lean) |
| Agreement of the signed limits with a specified heat carrier | Scaling and [comparison on every product](ChargeLimit/ProductReadings.lean), or the equivalent countable version with the product jet estimate |

The first test also permits [subsequence extraction](ChargeLimit/ProductSequence.lean)
when convergence is unavailable. The extracted subsequence then works for
every ordered test at every order.

## Why the uncountable version needs no separate estimate

Fix a separated product $g$ and multiply the argument of each finite
functional by $g$. This allows arbitrary Schwartz inputs in the remaining
factor. Inserting an arbitrary product still gives a separated product.
The resulting forms are separately continuous and linear by
[finite evaluation](ChargeLimit/LatticeSlots.lean).

Suppose a sequence $G_n$ of such joint functionals tends to zero on
every product. Map the one-variable factors to the sequence
$(G_n(\bigotimes f_i))_n\in c_0$. In any one slot, boundedness at
each input and the uniform boundedness principle give continuity into
the sup norm of $c_0$. The [product seminorm estimate](ChargeLimit/JointBound.lean)
and the Banach-valued Schwartz kernel theorem now give a continuous
linear map on the joint Schwartz space with values in $c_0$. Each
coordinate agrees with $G_n$ on products. Tensor density identifies
it with $G_n$ everywhere. Thus [the entire sequence tends to zero
on every joint test](ChargeLimit/SequenceKernel.lean).

Use this result for differences of two tails to obtain the Cauchy
claim. For boundedness, failure on a joint test would give a selection
of indices with responses larger in modulus than $n+2$. Divide the
selected functionals by $n+2$. They converge to zero on every product,
contradicting the joint response. [Both arguments](ChargeLimit/PacketControl.lean)
are independent of the sign of the functional.

Finally cover the support of the original ordered test by finitely many
rectangles on which the corresponding separated masks equal one.
Peel off one masked test at a time. The remainder vanishes on that
rectangle. This [finite decomposition](ChargeLimit/ProductSequence.lean)
stays inside the strict chamber and leaves no contact-term assumption.

## What countable testing costs

In each compact panel take a countable dense subset of the **set of
product tests in the panel**, with its induced Schwartz topology.
The choices depend only on the order and panel, before the lattice
sequence is specified. They are classical existence choices.
For a fixed panel and label list require one finite list of joint
Schwartz seminorms and one integer multiplier bounding every chosen
product at every regulator index. Each inequality involves just one
product. Density extends these bounds to all products in the panel.
The first theorem in the table then supplies joint boundedness. Uniform
boundedness on the panel gives equicontinuity, so the Cauchy tests on
the chosen products extend to every product there. Conversely a
converging full sequence has precisely such estimates. The proof is in
[PacketSamples](ChargeLimit/PacketSamples.lean).

## One conditional implication to the article

[Heat.CarrierChecks.charged and construct](ChargeLimit/CarrierTests.lean)
combine the countable signed tests with the [Hilbert-space argument](VECTORS.md).
The comparison targets are the clock integrals of the compact spatial
smears at one admissible positive split per product. The chart tests
are weighted sums of the interior heat kernel at the chosen strict
configurations. The [regulated Ward tests](ChargeLimit/HeatWard.lean)
compare a vacuum scalar and finite word vectors as the common positive
heat parameter tends to zero. Their equivalence to the word conditions
uses strong convergence and the exact Gram identity.

These are sufficient hypotheses on the canonical regulator sequence,
one carrier with its adjoint identities, and common coefficients. The
short-distance input is still the finite-regulator comparison
`Free.LatticeShort`. The theorem neither constructs the microscopic
sequence nor verifies its comparisons. Only the testing equivalences
in the table are asserted to be necessary.
