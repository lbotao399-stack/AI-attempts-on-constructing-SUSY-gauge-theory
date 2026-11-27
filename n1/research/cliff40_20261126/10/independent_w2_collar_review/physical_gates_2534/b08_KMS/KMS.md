# Lower-order positive KMS acquisition of original N36 β8 source norm envelopes
Actual unfluxed periodic-space, AP-time Wilson–Majorana physical T at fixed β_W=8, N=36, t=12 and |m|≤1/20155392. Pinned same-law signed vacuum positive proof #160 680b44b7 and native linear bounds 137808bd, plus original complete physical χ strip source. No β4 fixed field or isolated background reused. No samples/GPU/Git.

## Physical autocorrelation words at one period, one mass and a genuinely shared probe
The actual normalized zero-spatial-momentum full source is the original spatial sum divided by sqrt(V_s) on both sides; replacing the point full χ probe in the full translation-invariant trace is exact with the paired scaling. Use A the true complete two-step source strip, for full χ or purely electric χ^E on the original sink only. Define the actual four-spin-component positive autocorrelation
```
U_A(k)=Σ_spin {Tr[T^(N−k−2) A T^(k−2) A†]
              +Tr[T^(k−2) A T^(N−k−2) A†]}/(2 Z_36).
```
This is a positive Hilbert–Schmidt squared norm on each ordered split. Adjoint **swaps** the two weighted orders, so U_{A†}=U_A with no assumption of individual self-adjoint strip ordering. The original reflected probe also includes unitary spin rotation C; spin summation leaves this equality exact. Therefore all the *right hand probe* norms for both target rows are the same full χ acquisition, not separate source calls. Operator adjoint uses the exact reflected canonical source polynomial and physical Gauss projection; this is not taking absolute values of native pathwise traces. The original spectral anti or sym identities are used only for the actual full β8 trace.

## Exact KMS gap curvature without a high-order cutoff or shifted period
For pair ratio r=λ_lo/λ_hi and gap g=−log r, write w_s(k) for the average of its two weights (normalization 1/Z_36). In terms of the same positive spectral weights at t=12,
```
Δ2_A := (U_A(10)+U_A(14))/2 − U_A(12)
      = 2 Σ w_s(t) sinh²(g) |A_rs|² ≥ 0.
|h_a| = w_s(t) sinh(g).
```
This follows exactly from cosh addition and cosh(2g)−1=2sinh²g. No transfer diagonalization is necessary to produce the trace inputs. At original k=10,12,14 the two powers (p,q) are (24,8),(22,10),(20,12), all even: use integer sandwich powers and directly squared Hilbert–Schmidt norms, not a cancellation-rich Chebyshev expansion. All words are original AP N36 and use the same physical Z_36. Keep full source and adjoint placement; distinct words are not distinct normalized temperatures.

Useful upper bounds for one source:
```
Σ |h_a| |A|² ≤ sqrt(U_A(12) Δ2_A /2),
E_near (xi w_s, xi≤xi*) ≤ min(xi* U_A(12), (1/2)sqrt(U_A(12) Δ2_A /2)),
E_far (−h_s, far subset) ≤ (U_A(10)−U_A(14))/4 .
```
The near inequality uses xi=(1−r)/(1+r)≤sinh(g)/2, and the far uses monotone KMS slope and sinh(2g)≥2sinh(g) at t≤N/2. This gives conservative same-source positive near/far envelopes, not lower tails or a signed directional moment.

For the original signed mixed anti rows, place the gap weight entirely onto the shared reflected full χ and keep the sink ordinary norm:
```
|∂G1^(Φχ)| ≤ 2 sqrt[ U_Φ(12) Δ2_χ /2 ], Φ=χE (tau2) or χ (∂c1=s2+2tau2).
```
This is ordinary weighted Frobenius Cauchy–Schwarz with the complete spin contraction, rather than a surrogate electric-only probe. The tighter imputed acceptance needs only **four grouped positive words** U_χ(10,12,14), U_χE(12); there is no additional point χ or reflected-source acquisition. A looser **three grouped word** version drops χ(12): monotonicity Uχ(10)≥Uχ(12)≥Uχ(14) implies Δ2χ≤[Uχ(10)−Uχ(14)]/2 and Uχ(12)≤Uχ(10). Each grouped word includes two true time placements and four spin components; with no sharing, the tighter plan uses ≤512 T-on-HS source actions (4×2×4×16), not 512 simple physical vector matvecs or measured wall time. These are norm **upper envelopes**, not the signed polarization from BETA8.md; if 
absolute tails cannot be shown small, use actual signed Gram differences/direct marks. χ-only cannot recover the mixed tau2: 
keeping total χ fixed while varying its electric/magnetic split leaves all χ self norms unchanged, and no actual physical identity bounding that split by χ diagonals was supplied.

## Strict width and honest open item
Let U_hi bound both Uχ12 and UχE12, using the same normalization, and let Δ_hi be outward curvature. To certify both omitted derivatives below ε=2.5e−8, require (Δ_hi ≤ ε²/(2 U_hi)) (for U_hi=0, actual source marks zero). With a genuinely verified U_hi≤1 and measured central curvature near zero, this would require Δ_hi≤3.125e−16; independent normalized autocorrelation words with equal halfwidth w incur curvature width 2w, so target w≤1.5625e−16 (or better if actual U_hi>1). These are mathematically actionable thresholds, far stricter than signed cross-norm subtraction in general; there is presently no actual U_hi≤1, small curvature, or β8 KMS source-value receipt. Slightly looser two-χ-lag estimate can only become useful if its actual monotone drop is certified tiny. The checker only clamps a lower curvature to known positivity; contradictory negative upper curvature or impossible monotonic receipt is rejected. If evaluating raw numerators, cancel curvature with shared Z36 before division/outward normalizing, and keep same mass and source provenance. Whole-cap Z36 positivity/ratio bound does not control clover norm change across mass; cap-wide use needs actual source intervals and errors on that tube. The prior beta8 sign-to-absolute result is for standard unreflected original linear/fixed-degree marks; applying it to arbitrary adjoint strip words requires the same-law exact coherent mapping and coefficient control first.

A physical positive KMS word can in principle be contracted with the complete original coherent strips and their adjoints (same raw Z), but the true Gauss-projected interacting source/transfer contractions are uncomputed, and no small off-lattice model or β4 chart substitutes. Even a proved sharp absolute error leaves endpoint orientation and true Ward D requiring additional signed rows. Replay `python3 -W error -B check.py > kms.json`; exact arithmetic verifies KMS formulas with a labelled auxiliary finite spectrum and the interval threshold/refusal rules, not actual native β8 values. No production, sample, GPU or Git.
