# Deterministic exact qS scalar polynomial identity: completed modular transcript
Signed /root/944_ward_math, Dec 27, 2026 UTC. These are the complete PASS lines actually observed from the three independent exact source-evaluation executions. Partial later primes and interrupted optional big-modulus jobs are deliberately excluded. All eight primes are different, trial-prime verified by the scripts, each with exact 349-column unit-pivot rank and all selected source numerator evaluations equal to the candidate multiplied by ω (safe denominator).

## Exact implementation files
- check_E15_qS_scalar_polynomial_exact_fast_multimod_unisolvent_dec27.py (one derivative at a time).
- check_E15_qS_scalar_polynomial_exact_fast_multimod_multidual_dec27.py (four exact affine dual derivatives share primal, same source).
- check_E15_qS_scalar_polynomial_exact_fast_multimod_cached_dec27.py (same multidual; caches are exact coefficient memoization and cleared per sample batch).
- Exact candidate E15-2-qS-scalar-rational-candidate-polynomial-dec27.json.

## Observed transcript
Run one, exact original fast modular:
PRIME rank 67108837 349
prime progress 67108837 0
prime progress 67108837 64
prime progress 67108837 128
prime progress 67108837 192
prime progress 67108837 256
prime progress 67108837 320
PRIME ALL PASS 67108837 349 sec 362.6068606376648

PRIME rank 67108757 349
prime progress 67108757 0
prime progress 67108757 64
prime progress 67108757 128
prime progress 67108757 192
prime progress 67108757 256
prime progress 67108757 320
PRIME ALL PASS 67108757 349 sec 375.0718424320221

Run two, exact multidual:
PRIME rank 67108669 349
prime progress 67108669 0
prime progress 67108669 175
PRIME ALL PASS 67108669 349 sec 164.05171632766724

PRIME rank 67108661 349
prime progress 67108661 0
prime progress 67108661 175
PRIME ALL PASS 67108661 349 sec 173.82885265350342

PRIME rank 67108597 349
prime progress 67108597 0
prime progress 67108597 175
PRIME ALL PASS 67108597 349 sec 172.10493922233582

Run three, cached multidual:
PRIME rank 67108453 349
prime progress 67108453 0
PRIME ALL PASS 67108453 349 sec 149.71391034126282

PRIME rank 67108373 349
prime progress 67108373 0
PRIME ALL PASS 67108373 349 sec 140.17240929603577

PRIME rank 67108109 349
prime progress 67108109 0
PRIME ALL PASS 67108109 349 sec 135.28970575332642

Correct product (exact integer):
411361084317405843319899079246596133084428179533291913230032097
This has binary length 208, in particular exceeds 2^207 and the independently audited cleared real Laurent coefficient bound 2^155. The optional 2^1024+1 quadratic-Ω verifier had rank194 and PASS first eight mirrored nodes / first sixteen full-Weyl nodes, but was interrupted and is not needed or counted. Earlier small-prime interpolation and numerical diagnostics are not used as exact identity proof.

## Independent deterministic identity and interval ACCEPT (947local)
I read the full observed transcript above and all three exact implementation files. Each rank349 evaluation covers its whole selected node list: six consecutive 64-size batches (last truncated to 29), two 175-size batches (last174), or one 349-size batch. I independently extracted each CAND JSON and checked exact equality with the original candidate's 170 terms and denominator24. Full trial division independently confirms all eight distinct reported primes are prime and congruent5 mod8; exact BigInt product is 411361084317405843319899079246596133084428179533291913230032097 >2^207. Each script verifies i²=−1, each ω point satisfies ω²=13−6e1+2e2, excludes all required denominator zeros, and the unit-pivot rank of the encompassing 194 weight≤13 P basis plus 155 weight≤12 ωP basis. Hence equality at all selected nodes implies zero residual polynomial modulo that prime, not statistical interpolation. The candidate is multiplied by ω to clear the safe higher denominator ω⁵ rather than assuming the fitted smaller ω⁴.

Exact source implementation audited: int64 values reduced after every product, max dot-product inner length<384 gives <384·2^52<2^61; finite spin/color einsum reductions and modular elimination within int64. Half-angle phases, actual Wilson/overlap D1/D2+same-link seagull, left-clover tangent, split hard opens, ordered exterior and coherent EOM subtraction are the same previously independently checked primitive. Multidual script computes four coordinate derivatives separately by exact product/quotient/einsum Leibniz; shared primal doesn't mix derivatives. Cached variant clears all actual source caches for each batch and prime, retains n0=I and exact keys comprising momenta/tag directions/colors (pure spin S1/S2/SS independent of color). Inverse cache is keyed by complete shape and bytes, immutable reduced values, and clears each batch. Both optimizations algebraically identical to original single-dual. Full Weyl trace averages chiral blocks (C,γμν block diagonal) with denominators16/48 rather than8/24; exact linear parity exchanges the two without extra sign. Complete scalar covariant sum is invariant under full signed permutations, so symmetric in c_i=cos k_i after even Laurent conversion.

Independent real Laurent proof: z_i=e^{ik_i/2}, cos and i sin have real rational Laurent coefficients. The actual S1/S2 H1×i, seagull, D0, velocity and Flinear are real Clifford-polynomial combinations over this ring; U_c=i[b+c(Xγ−γY)+bXY] is real since X,Y and b carry odd sine factors (−i times real Laurent), and CLleft phase monomials are real. One affine derivative contributes i times a real Laurent coefficient, incl phase, trigonometric and ω derivatives, divided by i in the reader. Polar epsilon contraction gives −V^T C γ FK γ R; using the C-transpose anti-involution γ→−γ, reverse real Clifford word, the exterior and E score remain C times real Clifford words. C^-1 scalar trace cancels C, γμγν/Γ are real Clifford words, whose traces are real integers. Thus cleared residual coefficients are REAL integers, no Gaussian norm squaring.

Independent refined height: total Laurent numerator ℓ1<2^76 with conservative actual assignment count<2^16, ω² reduction factor<2^36, common dyadic denominator2^40·3 (hard D2′≤2^14, Flinear/velocity≤2^5, scalar and ordered half≤2^5·3, missing d³≤2³, ω² reduction≤2^7; CL/U products smaller), so coefficient<2^155. More conservative backup sufficient: previous independently proved unreduced Laurent ℓ1<2^104, ω² relation reduction<2^36, relaxed common denominator2^48·3^4<2^55 (strict over the verified dyadic bound), cleared REAL coefficient<2^196 including candidate. Both are below exact CRT product >2^207. Zero symmetric-coordinate coefficients modulo all primes imply zero reduced Laurent coefficients modulo all primes after the exact substitution, whose denominators are units. Hence every cleared real coefficient is exactly zero and the candidate identity is deterministic. No need partial big-modulus checks.

Candidate→stable P84,Q71 conversion independently checked by exact BigInt symbolic coefficient map and interval POLY JSON identical. Earlier directed moment–Cauchy interval audit in E15-2-qS-interval-independent-audit-947local-dec27.md now applies unconditionally to this ORDINARY hard scalar. N128 lower 0.07991281919 strictly exceeds physical comparator 3/(4π²)=0.07599088773 for CA=2. This is an ordinary exact coefficient discrepancy. Original proper B_S nonnull physical interpretation still requires inherited actual same-source high-age/stationary source model, coherent EOM/profile restoration, actual signed mass/current reference calibration. Under those explicit hypotheses B_S=W_raw−qS has this nonzero gradient difference; not full simultaneous E15, no grade. Original Generation actual-profile same-sharp B_R trace contribution and outer ratio separate notes identify +d/9 Jflat relative to physical qR_trace −Jflat/3, d=(J_raw−J_phys)/J_phys, and its original ordinary outer compact ledger −d/3 times existing pair. Same proper Hreg contribution opposite, genuine all-group original incidence still independent. Signed 947local Dec27.
