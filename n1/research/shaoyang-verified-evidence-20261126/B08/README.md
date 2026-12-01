# Finite-volume full-probe Ward signs: all modes, outward arithmetic

**Pinned formulas.** [PR81 at 43e9be571916c970549ea327bff3f362dd98b2b1, (4) and §3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md#L42-L128) and its [finite-pole implementation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/verify_ward.py#L75-L132). The result is the **finite-volume leading g→0 coefficient**, with original probe chi, original mixing/current/trace contractions and t=N/3. It is not a new full compact finite-positive-coupling evaluation, and it makes no claim about a fixed output coupling.

Let scaled channels be c*=N⁴c/g² and (tau*,s*)=N⁵(tau,s)/g², interpreted first at their PR81 leading coefficients. Then D*=c1* tau2*−c2* tau1*=N⁹δ/g⁴ and H*=s2* tau1*−s1* tau2*=N¹⁰H/g⁴. The ratio H*/D* checks N F, never the sign computation. The zero-spatial clover contributions are the prescribed three electric −2/N and three magnetic +1/N terms with the exact antiperiodic fermion powers. The nonzero periodic clover Gram omits the four-dimensional origin as in PR81; both images of each pole are present. In particular, replacing the harmonic contribution by a free propagator or switching any source changes the question.

## Execution and certificate

Run: python3 -I -B ward_finite_tree_interval.py --periods 12 18 24

Dependencies: Python, SymPy 1.14.0 for exact integer spin traces, and mpmath 1.3.0 for outward basic interval arithmetic and square roots. No input uses a binary floating literal. Machin's identity gives rational π enclosure from two alternating series (30 terms each with explicit remainder). Each sine/cosine uses a Taylor polynomial and explicit common Lagrange remainder 4^64/64!. The quantities exp(−ω) are instead evaluated algebraically as 1/(1+a+sqrt(a(a+2))) for cosh(ω)=1+a; integer powers include both near and far winding images. All possible spatial momenta enter, with the multiplicities of signed spatial permutations checked to sum to N³. The temporal sum is evaluated by the exact two-pole formula plus the separate harmonic mode, so **no unbounded mode truncation or infinite momentum tail remains**. The t±1 evaluations remain separate before taking their centered difference.

The first row per period in the log evaluates the **entire** interval |m|≤1/2592 as a single rational closed box. Rounded inward to integer statements, all three tree signs are positive everywhere in that original physical cap:

| N | Strict lower D* | Strict lower H* | Upper max absolute scaled channel |
|---:|---:|---:|---:|
| 12 | 16157 | 15670 | 354 |
| 18 | 10625 | 1801 | 247 |
| 24 | 9099 | 131 | 219 |

Thus the historical three periods **cannot provide opposite original Ward mass faces anywhere in the allowed bare cap at leading order**, even though D*>0. This is more than a comparison at the tabulated masses. The m=0 N F values from the outward pole reconstruction match the historical pinned verifier values at all three periods to below 10⁻¹². That comparison tests the original normalization but does not provide the rigorous finite-coupling remainder.

## What a physical finite-g comparison would require

If the actual finite-g scaled **signed** D*,H* on this same closed mass interval were bounded within errors (e_D,e_H) of the leading coefficients, then e_D below the D* floor retains denominator rank and e_H below the H* floor retains the positive sign. Such a comparison would exclude a genuine negative mass face at these cutoffs, not certify one. In particular a physical H=0 in this interval, with the original rank and normalizer, requires a scaled signed numerator correction at least 15670, 1801 or 131 respectively relative to this bare tree reference. For signs on the whole interval only an error on the whole interval suffices.

An equivalent sufficient per-channel error target (all six scaled channel errors at most ε) follows from 4Mε+2ε² as an upper bound on either determinant difference when M bounds each tree coefficient. For N=12,18,24 respectively, ε≤10, 9/5, or 149/1000 preserves both strict signs using the integer caps above. The source does not establish those errors for any named finite positive g. This calculation also does not furnish terminal-coupling signs or certify the #149 actual admitted domain. Applied to a rotated/blocked representation, errors must refer to the same signed compact measure and physical source transports rather than unnormalized estimator noise.

## A finite-size repair with no change to the original mass cap

A further complete replay at N=42, t=14 finds an original full-probe **tree-level** bracket within the same cap, without taking N→∞:

Run: python3 -I -B ward_finite_tree_interval.py --periods 42 --bracket

- D*>7737 uniformly on the full mass interval.
- H*<−41 at m=−1/2592; H*>91 at m=0; and H*>0 at m=1/2592.
- Maximum absolute scaled channel over all masses is <203.

Consequently, if a future supplier validates finite-g normalized errors of ≤1/20 in each of the six scaled channels uniformly on this same interval, the determinant and opposite endpoint signs persist, because 4×203/20+2/400=40.605<41. In original normalized channel units this uniform sufficient tolerance is g²/62,233,920 for each c channel and g²/2,613,824,640 for each differentiated channel. For coexistence of the two signs only, H* needs separate signed remainder enclosures at these two points, not the whole interval; use the D* bound on the entire claimed rank domain. An equal hierarchy for the fixed-output problem would require this control over a bare-coupling strip and two independently validated terminal coupling faces. Neither constant nor coupling threshold is currently certified for the actual interacting measure. N=42 is a concrete tested bracket candidate, not asserted minimal.

## Independent adjudication (2026-11-26)

The independent replay matched the archived outward intervals. The [pinned original PR81 §1](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/43e9be571916c970549ea327bff3f362dd98b2b1/n1/research/wilson_compact_ward_root/README.md) supplies convergence of all six scaled channels for fixed periods as the bare coupling decreases to zero, uniformly on the compact real mass interval. With N=42 fixed, strict opposite endpoints and the denominator floor therefore imply an interacting original-Ward zero for every sufficiently small positive bare coupling, with no explicit positive threshold. This is fixed bare coupling, not fixed renormalized output, uniqueness or a uniform trajectory. B08 remains at tier E2 and does not add to official acceptance.

## Noncentral flats and the central Haar chart

The [rooted central Haar density](ward_rooted_haar_density.md) fixes the determinant and a finite injective radius. The [explicit noncentral flat](ward_noncentral_complement.md) obstructs a blanket exponential complement bound even outside all sixteen central charts; the result includes a positive Haar region and a separate normal quadratic bound. See the [independent audit](ward_noncentral_independent_audit.md). No bound on the whole signed complement or fixed-output trajectory is claimed.
