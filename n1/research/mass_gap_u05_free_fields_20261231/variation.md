# Extending the variation through ordered words

Use the [basis](basis.md) on the full smooth quotient, a fixed
splitting and the [Ward experiment](task.md). The current $J$
itself can be any four labels.

## One field per generator

An [`Assign`](Extension.lean#L32) gives a field $X_{nj}$ for each origin $e_{nj}$.
For an integer cost $r\ge0$, [`bounded`](Extension.lean#L34) is just
$X_{nj}\in E_{n+2+r}$. Seek a complex-linear endomorphism $T$
which [`agreesOn`](Extension.lean#L40) these data, has [`overhead`](Extension.lean#L37) at most $r$ on
the filtration and commutes with each $D_\mu$. The formula is

$$
                 T v_{nj\gamma}
          =\operatorname{reverseD}(\gamma) X_{nj}.
$$

Use [`prolongation`](Extension.lean#L45) and [`prolongation_vec`](Extension.lean#L48) to define it
linearly. At the empty list it gives [`prolongation_agrees`](Extension.lean#L52).
Prepending a signed derivative on both sides gives
[`prolongation_comm`](Extension.lean#L57). Induction in [`map_derivatives`](Extension.lean#L67) gives
necessity of every column of this formula for a commuting map,
hence [`prolongation_unique`](Extension.lean#L73). The cost bound on the inputs
suffices by [`prolongation_level`](Extension.lean#L79), since in weight $d$ every
column used costs at most $d$. Necessity follows by evaluating
the bound on an origin. This proves [`universal`](Extension.lean#L93) and the second
part of [`extension_law`](Result.lean#L60).

For $r=1$ this is exactly the filtration cost of a supersymmetry
variation. It is a statement of uniqueness for **prescribed**
values on all the origins. The physical measurements might not
determine all these values on the label space.

## Spectators in their original order

Fix the selection and the current. For a proposed image $W$ of
$V$ and scalar $z$, use the ordered difference [`residual`](Spectators.lean#L92) in
(1) of [the question](task.md). A [`reading`](Spectators.lean#L103) requires this
difference to be Tiny for all allowed plateau functions and
spectators. The weaker [`readingOn`](Spectators.lean#L108) uses [`reduced`](Spectators.lean#L35) words in
which each spectator label is [`elementary`](Extension.lean#L109), i.e. an origin.
Lengths and tests remain unrestricted subject to the plateau.

Here are the exact finite identities used for this reduction.
With an arbitrary prefix and suffix held fixed, the ordinary
correlation is additive and homogeneous at the intervening
slot by [`slot_add`](Responses.lean#L80), [`slot_mul`](Responses.lean#L93) and [`slot_zero`](Responses.lean#L114). This
uses the good integrable words and linearity of centered
insertion. For a compatible table,

$$
 \langle l\,(D_\mu V)(f)\,w\rangle
          =-\langle l\,V(\partial_\mu f)\,w\rangle
$$

by [`slot_der`](Responses.lean#L103). The test derivative is taken in the spacetime
index $\mu$. The stored profile convention accounts for the cyclic
change of direction. The formula keeps both words exactly where
they occurred. In particular there is no interchange of two odd
letters. These three rules define the subspace [`responses`](Responses.lean#L169).
Ordinary brackets with and without extra prefixes lie there by
[`corr_mem`](Responses.lean#L184) and [`corr_plain`](Responses.lean#L191), and the sum defining the current
flux does too by [`flux_mem`](Responses.lean#L194). Hence [`residual_mem`](Spectators.lean#L97) for their
linear combination.

Differentiating a compact test decreases its closed support in
the sense of inclusion. The disjointness and separation checks
are [`disjoint_change`](Responses.lean#L127) and [`sep_change`](Responses.lean#L137). They preserve the
plateau for a changed mark by [`plate_left`](Responses.lean#L149) and for any intervening
spectator by [`plate_right`](Responses.lean#L154).

Now keep a reduced prefix and prove the result for the remaining
suffix by induction on its length. For its next slot, with an
arbitrary test and the same suffix, use [`elementary_induction`](Extension.lean#L112)
on the label. For an origin move the slot to the *end of the prefix*
by [`reduced_end`](Spectators.lean#L38), then apply the shorter induction. For zero,
addition and scalar multiplication use the exact finite rules and
linearity of Tiny. For a derivative use the previous label with the
differentiated test and a minus sign. All the premises still hold
on that test. This proves [`spectators`](Spectators.lean#L46), and applied to the
residual proves [`reading_iff`](Spectators.lean#L113). Neither the length of the word nor
the cutoff needs a bound uniform in this induction.

## The marked field

For a fixed $V,W$, require a scalar for each selection and test
in a reduced reading. This is [`fits`](Shells.lean#L34). The original flux identity
implies this by [`restricted`](Shells.lean#L38). For the converse suppose $T$ commutes
with all four total derivatives and the fits hold on the origins
with $W=T V$.

Fix a selection. Apply elementary induction to the property
that *for every test* a scalar gives a full reading. At an origin
use the spectator result. The zero, sum and homogeneous cases are
[`reading.zero`](Spectators.lean#L188), [`reading.add`](Spectators.lean#L161) and [`reading.mul`](Spectators.lean#L170), using
[`flux_add`](Spectators.lean#L137) and [`flux_mul`](Spectators.lean#L145). For $D_\mu V$ take the scalar
for $V$ tested at $\partial_\mu g$, then negate the scalar.
The finite identity [`flux_D`](Spectators.lean#L153) differentiates only the marked
leg. The same identity for the ordinary insertion uses
$T D_\mu = D_\mu T$. The ordinary spectator word is untouched.
This proves [`reading.der`](Spectators.lean#L179) and completes [`ward_of_core`](Shells.lean#L44).
The equivalence is [`core_iff`](Shells.lean#L71).

In particular the existence question can be settled solely on
the origins and then extended. The [measurement criterion](panels.md)
ensures one field is available at each origin with the requisite
weight even when the finite data are individually inconclusive.
