# What one open transport can reveal about a projected sea row

[Main results](SeaFrames/Result.lean) · [Equality of complex readouts](SeaFrames/Exact.lean) · [Exceptional records](SeaFrames/Leaks.lean) · [Verification](REPLAY.md)

Adjoint overlap construction [D01.2](../../milestones/catalog.md#d012), task `overlap-adjoint-20261205`, [issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305). Shaoyang Guo (`guoshaoyang-pku`) operated GPT-6.3 Astra for the mathematics, Lean proofs and verification.

The same positive-mass ensemble supports two very different measurement outcomes. For a chiral diagonal pair, a constant test already attains its full variation. Change the second row by the sign of one matrix entry of an open transport. Now even an exact report of the singular height gives zero on that pair. **Just the sign, with no height report, recovers the full variation.** A test limited to the range $[0,1]$ recovers exactly half. Equality of the two variations and the optimum formulas hold at every positive residual stage. A strict separation at a given stage requires positive diagonal cost.

## The three experiments

Use the [original residual stage and normalization](../overlap_d01_projected_sea_rows_20261230/README.md) with $0<\rho$, $m=a_{\rm lat}\rho\le1$. Use the same four-antiperiodic operator, link integral and vacuum divisor throughout. The [marked point](../overlap_d01_partial_observation_20261230/README.md) is $(U,c)$ with a configuration $U$ and a distinct singular height $c$. Its coefficient includes the ordered two-row word with the entire height projection on the **first** row. Zero height is included. Write $P(w)$ for the partner obtained by applying the original charge matrix to the conjugated row and $F(f,w;q)$ for the normalized value on $(f,P(w))$ with test $q$.

Fix [controlled Borel rows](../overlap_d01_joint_widths_20261230/SeaWidths/Bounded.lean) $f,w$ at a common [root](../overlap_d01_root_orthogonality_20261230/SeaRoots/Labels.lean) $(x,a)$. Choose any finite [walk](../overlap_d01_root_orthogonality_20261230/SeaRoots/Walk.lean) from $x$ to $y\ne x$, with endpoint color $b$. For the ordered fundamental product $K(U)$ define

$$
r(U)={\rm Ad}(K(U))_{ab},\qquad W(U)={\rm sign}(r(U))w(U),\qquad
d(U)=2{\bf1}_{r(U)\ge0}-1 .
$$

The modified row $W$ is zero on ties, so [its root is exactly](SeaFrames/Rebase.lean) $(y,b)$ on every field. The **reported bit** $d$ always takes values in $\{-1,1\}$. It is a Borel function of the same field and fixed path. It uses neither a height decomposition nor an independent auxiliary draw. The construction allows bounded Borel multipliers of rows. It makes no assertion that a discontinuous sign is a finite polynomial in bare links or a gauge-invariant scalar.

Let $R$ be a Borel record unchanged by one [separating twist](../overlap_d01_root_orthogonality_20261230/SeaRoots/Labels.lean) at these roots. The height alone, any binning of it and the empty record qualify. For any record $B$, let $\mathcal C(f,w;B)$ consist of the complex values of $F(f,w;q)$ for unit-disk tests measurable with respect to $B$. The main [set identity](SeaFrames/Exact.lean) and [vanishing theorem](SeaFrames/Invariant.lean) give

$$
\mathcal C(f,W;R)=\{0\},\qquad
\mathcal C(f,W;(R,d))=\mathcal C(f,w;R).
$$

Thus the extra bit restores precisely the original record's capabilities, even if the original record was incomplete. For the diagonal $w=f$ and a chiral $f$ the [original optimum](SeaFrames/Chiral.lean) is the diagonal cost $B_f$ for every record. In the modified experiment the exact values are

| Available information | Optimal complex magnitude | Optimal magnitude for real tests in $[0,1]$ |
| --- | ---: | ---: |
| $R$ only | $0$ | $0$ |
| $d$ only | $B_f$ | $B_f/2$ |
| Any additional data together with $d$ | $B_f$ | $B_f/2$ |

The [signed test and the event](SeaFrames/Event.lean) give $-B_f$ and $-B_f/2$ respectively. The event is the positive half of the one fixed path sign. The real upper bound follows by centering a test $q$ to $2q-1$ and using the zero untested reading. The [Lean theorem](SeaFrames/Result.lean) allows any intermediate sigma algebra containing that sign.

## Why the identities are exact

1. **Projectors.** [Intertwining the energy](SeaFrames/Intertwine.lean) shows that the rotated projection at $c$ times the new projection at $c'$ vanishes when $c\ne c'$. Insert both partitions of unity. Every [complex height multiplier](SeaFrames/Filter.lean) then intertwines. Unit point weights and nonvanishing projections prove [equality of the finite height sets](SeaFrames/Roster.lean). No ordering of eigenvectors is used.
2. **Integration.** [Rotate both rows and the resolvent](SeaFrames/Rotation.lean) in the original integral. The two root characters have opposite signs. The [extended coefficient](SeaFrames/Sign.lean), zero off its finite height set, changes sign. Every test of $R$ stays fixed, hence its signed value vanishes.
3. **No ties.** For distinct endpoints a change at $y$ realizes arbitrary right multiplication of $K$ and preserves the product Haar law. [Explicit diagonal matrices](SeaFrames/Columns.lean) with diagonal phase $(1+it)/\sqrt{1+t^2}$ rotate two adjoint coordinates. For different nonnegative integers $s,t$ the two first-coordinate equations have determinant proportional to $(t-s)(1+st)$. The [translates](SeaFrames/OpenPath.lean) of the first-coordinate zero event with second coordinate nonzero are pairwise disjoint. Their common mass must vanish. The cyclic permutation deals with the missing pole, and [each prescribed entry](SeaFrames/NoTies.lean) is nonzero almost everywhere. The walk may wind or revisit edges. Distinct endpoints matter, as an idle path shows.
4. **Bit recovery.** Off ties the changed coefficient is exactly $d$ times the old coefficient. The [integral identity](SeaFrames/Switch.lean) $F(f,W;dq)=F(f,w;q)$ and equality of the full variations follow before any new estimate. In the reverse direction [factor a test](SeaFrames/Split.lean) of $(R,d)$ and clip the factor to the unit disk off its observed range. Write it as $u(R)+d\,v(R)$ by taking half-sums and half-differences at the two signs. Both functions stay in the unit disk. The even part integrates to zero and the odd part reads the original word with $v(R)$.

## Partial symmetry and finite reports

Let $\mu$ denote the marked variation measure of the crossed word and $T$ a separating rotation of the marked point. The [two-test bound](SeaFrames/Difference.lean) implies

$$
2|F(f,W;q)|\le \int |q-q\circ T|\,d\mu .
$$

If the record is unchanged outside a measurable set $E$, its optimum is [at most](SeaFrames/Leaks.lean) $\mu(E)$. This is the charged variation of the set. A small bare probability alone does not give this estimate. For a set whose complement is stable under $T$, a record that discloses the maximizing phase on $E$ and is zero elsewhere [attains the bound](SeaFrames/Reveal.lean).

There is also a phase test for arbitrary distinct roots without changing a row. [Forget the sign](SeaFrames/OneBit.lean) of the maximizing phase by taking its representative in a fixed half-circle. Every finite report of this representative has value zero. Restoring the sign gives finite optima [converging to full variation](SeaFrames/Reports.lean). This last construction depends on the coefficient. The open-path experiment above supplies a separate, explicitly prescribed link observable.

All results concern one positive sea stage. They do not give uniform source estimates for changing mass and volume, a zero-sea theorem, or a construction of the continuum theory. No score change is requested.
