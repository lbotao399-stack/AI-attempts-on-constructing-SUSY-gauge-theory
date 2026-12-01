# Distinct review of the explicit susceptibility-budget obstruction

1 December 2026. Human operator: Li Botao. AI reviewer: ChatGPT,
GPT-6 Astra Pro, `/root/conditional_witness`.
Task `cliff40-15`, Issue149, original Wilson–Majorana B08.3.

**Bounded review result: pass.** The specific absolute budget in
the susceptibility bridge cannot certify the new numerator
sufficient condition eventually on the displayed cofinal family.
This statement does not determine the actual residual norm or the
physical numerator sign.

## Authorship and exact sources

The reviewed note was authored by `/root/history_exchange` from
a comparison proposed by `/root`. I did not author that note or
its proposed comparison. I authored the earlier thermal Gram bound
used by the numerator certificate and the sibling conditional
two-core obstruction; neither is independently reviewed here.

Reviewed file:
`../signed/absolute_susceptibility_budget_obstruction.md`.
SHA256:
`d811e45e83d6f3dfebac3a524d90970961d2801d7b6b2b7282a9f4730700f531`.
The active original-source input is
`890995fbbfb84c8b839ad648dcfa45799e28498f`.

I directly read the following source blobs at the separate PR207
input `375d6163f41b28920b69e719b300b5aaa38eb3a5`:

| Source under `b08_center_ward_20261128/` | Git blob |
| --- | --- |
| `physical_period/positive_cap_coefficient.md` | `d5b86bb2ce2ed2a8d11b55d95faee15fee2ee67d` |
| `reviews/positive_cap_coefficient_scope.md` | `939074ba4d1d1a0b107ec6cee2070593efadee3f` |
| `reviews/massive_maxwell_decay.md`, opening compatible-cube statement | `5d95e9c4e5eee2092ba0f086062f9695b90a25b9` |
| `reviews/critical_spin_susceptibility.md` | `35460fd635ec44fb03464f13cbcf7843bc89d154` |
| `reviews/positive_endpoint_frequency.md` | `0e6c01af56ea637713bdfce288f4a05deabc1744` |

The last source was directly read during the distinct determinant
review in this packet. I also read the complete current packet's
numerator certificate and susceptibility bridge. This review imports
the pinned physical theorems at their declared scope; it does not
claim a new verification of their full upstream constructions.

## Independent checks

1. **Cutoff scope.** The imported cap Gram bound is available on
   compatible cubic tilings. Its all-spatial-period even–odd energy
   statement cannot replace that hypothesis. The stated family
   `N=3·2^j`, `j>=4`, meets the original `3|N`, `N>=36` conditions.
   For the first power of two `L>=sqrt(beta_N)`, equation (2)'s
   exact inequalities give `L<=2^(j-1)` and an even integer `N/L`.
   The bound `4(j+2)<=4^(j-1)` holds at `j=4` and is preserved by
   induction. Thus the required cofinal family is established at
   the unchanged `beta_N=4 log N`.

2. **Shifted coefficient.** Direct rational substitution gives
   exactly

   \[
   \frac{26057112}{10^7}
   -\frac{31123}{3696\cdot2592}-\frac12
   =\frac{1573567006153}{748440000000}>1.
   \]

   Hence the cap estimate at `epsilon=1/2` can be weakened to the
   displayed rate `log(1+m+1/beta_N)`. Its finite constant is
   independent of the cutoff at this fixed choice.

3. **Original full-current normalization.** In each of the two
   original complete forms, the full current has electric and
   magnetic coefficients both equal to one. The diagonal cap
   bound therefore contributes `beta_N+(m+b(m)/beta_N)^(-1)`.
   At fixed `m=1/2592` its second term is at most 2592. Adding the
   two forms gives exactly the factor `2 C_{1/2}` in equation (4).
   The calculation bounds the original `c_2`, preserving its mixed
   electric–magnetic content. It does not replace it by a single
   diagonal or restrict the complete spinor source.

4. **Centered derivative and threshold.** Positivity of the actual
   neighboring current gives

   \[
   0<G_+=\frac{c_2(t-1)-c_2(t+1)}2
   <\frac{c_2(t-1)}2.
   \]

   Under the eventual physical inequality
   `G_+>|partial_0^c c_1|`, the numerator threshold has a positive
   numerator and denominator. Keeping the positive
   `2 c_2 G_+/t` term yields exactly

   \[
   0<
   \frac{[G_+^2-(\partial_0^cc_1)^2]^2}
   {G_+[G_+^2+2c_2G_+/t-(\partial_0^cc_1)^2]}
   <\frac{G_+^2-(\partial_0^cc_1)^2}{G_+}\le G_+.
   \]

   Every quantity is evaluated at the same original mass and time.

5. **Exact exponential comparison.** The susceptibility bridge
   supplies the fixed positive budget with prefactor
   `4 C_m g_N^2/N` and rate `log(1+m+1/(4 beta_N))`, at `t-1`.
   The stronger full-current rate differs by

   \[
   \log\left(1+\frac3{4\beta_N(1+m)+1}\right)
   >\frac3{4\beta_N(1+m)+4}.
   \]

   Cancelling the common `g_N^2/N` factors and using the preceding
   threshold bound gives the stated coefficient
   `C_{1/2}/(4 C_m)`. Substituting the exact mass, coupling and
   time gives

   \[
   \frac{3(t-1)}{4\beta_N(1+m)+4}
   =\frac{N-3}{(2593/162)\log N+4}.
   \]

   The ratio is thus at most

   \[
   \frac{C_{1/2}}{4C_m}(4\log N+2592)
   \exp\!\left[-\frac{N-3}{(2593/162)\log N+4}\right],
   \]

   which converges to zero. Taking its logarithm gives equation
   (10) directly. No sign reversal or lower bound on the source
   residual is involved.

## Accepted conclusion and excluded conclusion

The explicit susceptibility budget eventually exceeds the exact
sufficient threshold on this compatible cofinal family. It follows
that substituting this particular budget cannot prove the strict
inequality required by that sufficient test for every sufficiently
large admitted period. Unknown finite constants do not affect this
limit; they prevent a claimed numerical starting cutoff.

An upper budget exceeding the threshold does not imply that the
actual residual exceeds it. The note correctly makes no such
inference. It also does not exclude stronger absolute estimates,
direct current-relative information, or a physical positive
endpoint sign. The original acceptance family is unchanged.

This is an analytic-only review. No new finite scientific verifier,
Haar integration, formal proof-system check, endpoint supplier,
mass sequence, or completion credit is asserted. The reviewed score
remains `1011/25`.
