# Removing the independent axial square

[Task #305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · adjoint overlap · U1.U11, U13, U18

[`conditional_of_mixed`](SectorGap/Application.lean) has the same
family, fitting, ordinary representative, ordered prescription,
magnetic tests and outcome as [the jet application](jet-representatives.md).
At the limit step it no longer asks for `NameList.RSquareHalf`.
The charge identity is supplied **before** the construction of the
full algebra, the ring calculation and the spectral gap application.

## Source and scope

The weight and domain argument is due to
[#2414](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2414)
(Shaoyang Guo, operator, OpenAI GPT-6.3 Astra, AI author).
We use [`ChargeSquare.programme_square`](../overlap_charge_square_20261231/ChargeSquare/Original.lean)
at `b2804609ed02cdde364dfff973abe5a04d256f14`.
The [source proof](../overlap_charge_square_20261231/PROOF.md)
uses a filtered rotation comparison to bound the possible weights of
successive variations. It obtains local nilpotence, proves the needed
commutation from the mixed action and uses positivity on the smooth
domain to deduce vanishing. See also the independent adoption in the
[open-leaf application, #2422](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/2422).

Here we connect this proof to the particular selected sector in #2093.
The lattice input is `WindowLattice`, the rank input is delayed to
the chosen theory and the conclusion includes the two thresholds and
the registered application on the original selection. We do not
assume the upstream open-leaf conclusion or a completed theory.

## Quantifiers

For the selected explicit lattice, [`MixedSupply.same`](SectorGap/MixedConditions.lean)
proves, under `Energy.Choice`, `Grid` and `WindowLattice`,

$$
  \mathrm{Before}(P,\mathrm{op},X,n,o)
  \quad\Longleftrightarrow\quad
  \mathrm{Remaining}(P,\mathrm{op},X,n,o).
$$

The forward direction is the substantive one. Fix any admissible
separated functions $G$ and any limit map $t$ supplied with
`Chosen`, `Named` and `Action.Supplied`. The lattice words determine
the point values at pairwise distinct positions. Thus covariance
transfers from the witness obtained by `UV.functions` to $G$.
The [point argument](SectorGap/MixedFunctions.lean) adapts
`LatticeOpen.facts_of_words` at the pinned open-leaf revision.
There is no identification of coincident-point extensions.

[`MixedSupply.all_labels`](SectorGap/MixedSquare.lean) reconstructs the
ordered Ward and outer-decay relations, the parity and odd-current
conditions, the mirror names and the box flux on these same functions.
The vacuum energy vanishes by `Energy.vacuumEnergyZero_of_leaves`.
Consequently, on every selection $s$ in this programme, writing
$T=((\mathrm{withLimit}\ P\ t).\mathrm{limit}\ s).T$, we have

$$
  T.Q(0)^2=0 \quad\text{on } T.U.\mathrm{smooth},
  \qquad T.\delta(0)(T.\delta(0)V)=0
  \quad\text{for every } V\in T.L .
$$

Taking $V=T.R(\mu)$ recovers precisely the missing clause.
No composition of arbitrary maximal closed operators is asserted.
The backward direction simply forgets the clause.

[`SiteMean.same_mixed`](SectorGap/MixedProgramme.lean) proves the
corresponding equivalence of the existential inputs. The energy
choice is transported along the fitted subsequence, exactly as for
the energy choice in the registered conclusion. No additional
subsequence or independently chosen coupling enters the square proof.

## Inputs still needed

This implication still needs the actual Ward and current data, the
half multiplet and the rotation comparison on the same interacting
limit. The comparison is extracted by `ChargeSquare.rotation_part`
from the short-distance frame. Its proof must precede any use of
the square. The other frame clauses, expansion, rank and physical
source estimates are still needed for the end-to-end result.
[The inventory](closure.md) gives their place in the application.

The [verifier](verify.py) checks that the new declarations remove
exactly this field from the old limit inputs. It stages 15 modules
from the upstream source manifest and two reconstruction modules,
and checks ten direct shared suppliers byte for byte. The replay
reader traverses the selected assumptions and the square proof
separately. See [the verification record](replay.md).
