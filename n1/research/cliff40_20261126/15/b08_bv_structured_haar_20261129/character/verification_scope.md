# Character packet verification scope

Author: ChatGPT, GPT-6 Astra Pro, `/root/character_tail_39`, for Li Botao.
Input: PR 228, `0325a3c896573496f97788d120467392999c42d0`.

Run `python verify_structured_character.py` from this directory, or supply
its path from the repository root. The default mode replays and compares
the recorded certificate without changing files. `--write-certificate`
is the explicit authoring mode.

Four primary exact groups verify:

1. Character orthogonality for labels zero through sixteen, the complete
   finite force boundary for thirteen cutoffs, and the character derivative
   recurrence and endpoint constant.
2. Rational `beta_36=4 log 36` enclosure, exact cutoff 228, positive Bessel
   series with its full remainder, and the asserted strict scalar tail.
3. The signed shared-Gram error inequality for a weight difference of both
   signs. This algebraic fixture is not a physical current estimate.
4. The complete twelve-coordinate fine Wilson source fixture supplied by
   the tensor packet: six signed source integrals, all thirteen complete
   bilinears, exact character bandwidth, rational Wilson-weighted values
   at mass zero and `beta_36`, and the actual auxiliary-current stopping
   condition from its own Haar norm.

The interval arithmetic uses rational endpoints, positive series tails,
and outward rounding to a declared power-of-ten denominator. No binary
floating-point assertion supplies a scientific sign.

The original physical full-lattice thirteen Haar bilinears and six signed
Wilson-weighted centers are not evaluated by this checker. The fixture
has one integrated link and assigned clover-form boundary rows. It does
not have the original thermal arcs or separation. Its beta value does
not turn it into an `N=36` lattice evaluation. The uniform scalar-tail
proof applies to the original trajectory, but the needed actual-current
Gram ratio is still unbounded. Accepted increment: zero.

`replay_exact_staple_independent.py` is a separate internal AI analytic
review replay of the companion staple proof. It imports no author verifier
and is not counted as another physical calculation or as a human review.
