# Canonical protected charged/axial Fierz scalar on actual finite larger gauge states
Research-only, larger 4³×6 adjoint overlap, beta6, all-axis AP and periodic gauge. Uses canonical raw source definitions in root protected Fierz note and harmonic response note (December27): M_±=(1/2)X^T C P_±X, A_μ=(1/2)X^T C γ_μΓX, literal centered field-order P=−(D^-1−I)C^-1. No physical κ/r, stationarity, continuum or beyond-all-orders inference.

## Exact algebra/sign
Native C^-1=diag(J,−J), J_12=1, C=−C^-1 (Cplus=−J,Cminus=J). Raw B1=X0·X1 and B2=X2·X3 therefore M+=−B1, M−=B2; sym M=−(B21+B12)/2. A_μ=Σ_{αdotβ}(CγμΓ)_{αdotβ} X_α X_dotβ as antisymmetric bilinear; bμ=(CγμΓ)_+− (no complex conjugation). If neutral raw four matrix N_{αdotβ,γdotδ}, then ΣAA=Σμ bμ^T N bμ, including full local disconnected product. Axial means at x/y are bμ times neutral local means. Thus canonical protected F=ΣAA+4 sym M; ratio −ΣAA/(4 sym M), not raw Frobenius norm ratio.

At fixed ordered color pair a,b, q=P_+−, r=P_-+. Exact cross Wick identity K(B,B')=−1/2Σ B_ij B'_kl P_ik P_jl. Symbolic polynomial check arbitrary q,r:
 K+-=det q, K-+=det r,
 ΣAA_cross+2(K+-+K-+)=2det(q−r^T).
R=D^-1−I=P C^-1 because P=−R C^-1 and C=−C^-1. Extract R spin blocks per color (spin-major slot convention), vμ=tr_s(γμR)/4 and wμ=−tr_s(Γγμ R)/4. Odd Clifford R=γ·v+Γγ·w. γμC^-1 symmetric and ΓγμC^-1 antisymmetric, so q−r^T=−2 Σtμ wμ, tμ=(γμC^-1)_+−. Exact symbolic determinant det(Σtμ wμ)=Σ wμ². For real v,w (actual donor charge/γ-hermiticity symmetry), positive cross discrepancy = 8 Σ_{ab,μ} (wμ^{ab})². Store complex coefficients and test reality numerically; do not replace w² with absolute squares if reality invalid. Full discrepancy adds axial singleton Σμ aμ(x)aμ(y), which can have sign. Source phase i^4=1 of four slots; raw local means products retained. Exact symbolic checker and direct random complex/color algebra regression both pass. Fierz protected cancellation distinct from Frobenius R/B norm.

## Reuse of previous actual raw source matrices
Canonical AA, sym M and protected discrepancy reconstructed from actual archived .15 seed944871 raw neutral full/cross/mean matrices and B21/B12, own exact finite toron baseline. Aggregate equal-profile sum over ten pairs:
- actual AA −.0308420224941613; sym M .00771050567694718; Ffull +2.13627398974e−10; Fcross +2.13211685855e−10; axial singleton sum +4.15711775e−13; ratio .999999993073496.
- own flat Ffull −2.60e−18 roundoff; ratio .9999999999999999.
Actual profile Ffull positive real, 2.05e−12–6.68e−11; ratio deviation 2.79e−9–4.93e−8. This is the correctly normalized *raw scalar* ratio, not raw Frobenius ~1.98. Direct P blocks not previously archived for .15, so only scalar Wick reconstruction, not independent w projection on that sample.

Retrospective same source convention on other archived larger actual profiles:
| state | Ffull equal-profile sum | 1−protected ratio |
|--|--:|--:|
|cfg3|1.97162806e−10|7.34606e−9|
|cfg4|1.94705027e−10|8.24750e−9|
|independent seed944868|3.16300829e−10|1.22542e−8|
|conditional pair .2|1.95742195e−10|7.83864e−9|
|conditional pair .25|1.95800763e−10|7.81688e−9|
Corresponding own finite flat Ffull sums ~3.5–6.6e−18; ratio at machine eps. Conditional pair axial covariance (not full neutral matrix norm) 1.44349e−14/.2, 1.46213e−14/.25. Full/cross/local and conditional connected shifts preserved in data. These are arbitrary transient bare configurations/one-set conditional statistics, no equilibrium claim.

    python -B check_protected_fierz.py
    python -B canonical_from_rows.py >canonical_944871.jsonl
    python -B canonical_existing.py >canonical_existing.jsonl

## Direct .1 new independent enlarged sample
4³×6 seed944872, m=.1, altered h=[.45,1.25,.85,1.35] with independent gauge scramble, analytic all-AP flat spectrum (initial A_min .1213512, adjoint [.747740,−.200762,.247437,−.269381]). Fixed 800 gauge-only joint moves, p=.025, full angle .10, no adaptation. Exact spectral determinant MH, complete accepted/rejected proposed U,V,A archives. Candidate H projector re-used if accepted for literal centered source blocks, direct v/w, canonical AA/M_sym, axial local means/ratio and original bare source readers, ten separated profiles. No kernel inverse if A_min<1e−6. Record full P cross block and per-color w/v so independent Fierz discrepancy can be reconstructed without subtracting larger AA and M terms.

    python -B larger_bridge_fierz.py --seed 944872 --mass .1 --holonomy .45,1.25,.85,1.35 --steps 800 --angle .10 --toron-prob .025 >larger_944872.jsonl

Own exact finite flat toron baseline direct same profiles via analytic AP Fourier P:
    python -B flat_protected_944872.py >flat_protected_944872.jsonl
Direct determinant discrepancy exactly zero in floating algebra, w max8.67e−19 and 8Σw² max3.61e−35 (mathematically zero), axial singleton product≤3.56e−33, cancellation-derived Ffull max8.68e−19, ratio departure≤3.34e−16. This is the appropriate finite baseline, not continuum interpolation.

Live .1 candidate running; no actual accepted or rejected decision claimed until log completes. Same-geometry bare protected ratio deviations at fixed finite β do not establish continuum physical κ or nonperturbative correction.

## Completed actual .1 sample and direct quadratic pseudovector
Seed944872 accepted at m=.1: 22/27 provisional joint collective accepts (22/23 aligned), outer exact spectral MH logratio+.28120865 vs logu−.72801184. Retained adjoint [.747740,−.200762,.247437,−.269381]→[.631616,−.039478,.528281,−.227773], genuine μ3 displacement .280844. Min squared singular A .1213512→.1416134, Hgap1.021449,index0, max plaquette chord.0022013. Gauge/spectral runtime177.13s, full direct protected reader183.87s. Accepted actual raw U/V/A equal explicit archived proposal arrays; CRC/no pickle/support/holonomy/logratio/decision audit PASS. Actual terminal conditional Gaussian variance .1→0 .00324779 (vs .15→0 .0156911 and .2→0 .0470662 on same actual spectrum); conditional noise only, no gauge ESS.

Ten separated actual profiles, literal centered rel D residual3.983e−16, same-chiral defect3.388e−15. Canonical equal-profile sums:
- M_sym .0069965013556775035, ΣAA_full −.02798600529993564
- Fcross +1.231609761550255e−10
- independent 8Σ w² +1.2316097366044424e−10 (imag −8.45e−22), direct 2Σdet(q−r^T) +1.2316097366044367e−10
- axial singleton sum −3.8660374100237614e−13 (retained), Ffull +1.2277437232014257e−10
- aggregate ratio .9999999956130085, deviation4.3869915e−9.
Every profile Ffull real positive, range6.12e−13–3.02e−11. Nonzero pseudovector max |w|8.70239e−7, compared own flat w≤8.67e−19 numerical zero. This is direct detection of raw quadratic spin discrepancy, not inferred from Frobenius norms. Corresponding own finite flat Ffull≤8.68e−19 and ratio departure≤3.34e−16. Actual holonomy moves; canonical F vanishes on any invertible flat exactly by algebra, while nonzero actual Fcross agrees with quadratic pseudovector. This is a fixed finite raw gauge diagnostic, not a physical coefficient, continuum or nonperturbative flat term claim.

Per-profile audit maxima: q−r^T=−2tw defect1.94e−18; full Clifford reconstruction3.23e−16; w imaginary1.02e−16, v imaginary9.19e−17; det-vs-quadratic2.72e−24; Fcross-vs-det1.32e−18; Ffull-vs-det+singleton2.07e−18. Raw P cross blocks saved; independent replay reconstructed all w,v, AA/M_sym, axial singleton, discrepancy and ratio exactly from saved P/local means (zero deviation). Second independent direct native K(B,B')=−½Σ B_ij B'_kl P_ik P_jl numerical cross check, not reused neutral rows: maximum AA difference1.77e−18, M_sym4.34e−19, Fcross vs determinant2.21e−18. Exact symbolic arbitrary-complex q,r identity already passed. Numerical discrepancies consistent with subtracting larger bare values; no interval certification.

All code, exact actual candidate/retained archive and raw per-profile P/v/w, means and protected values retained locally. No repository writes.
