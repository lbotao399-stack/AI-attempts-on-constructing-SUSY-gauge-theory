# Independent native audit: R167 singleton radius and held-predictor split

D06 Issue #300 / evidence PR #303. Original Wilson–Majorana. Native
ChatGPT /root/singleton_review167, independent of the author. Input
757581676bcc9c82f6413dee0b21aa0df3a0dc09. Reviewed author's proof at
08c4ee26ef8bf203d50e8eb1b3f09d64fa473641; publication-ready proof
2fd59721d0564a695a24bbc22babd4f9590e6334 keeps the radial argument
unchanged and corrects literal control bytes and TeX in the terminal
argument, with no changed estimate.

1. With \(s=\kappa(1-\cos\theta)\), \(ds=\kappa\sin\theta\,d\theta\)
   on the interior, and \(\sin^2\theta=(s/\kappa)(2-s/\kappa)\).
   This gives the stated exact Haar factor. The normalized reference
   law has shape \(3/2\), unit rate. At frozen other links the sign
   reversal \(n\mapsto-n\) cancels the true linear force term after
   angular integration. The true uniform \(|\Delta F_*|\le C\theta\)
   gives a bounded-exponent Taylor remainder; the uniform Hessian
   gives the remaining \(CH\theta^2\) price. Both estimates work up
   to the antipode by the great-circle path. The elementary
   \(1-\cos\theta\gtrsim\theta^2\) bound prices the correction globally;
   outside the support \(\lvert w-1\rvert=1\le C Hs/\kappa\).
   Integrating weight and weight times fixed Gamma moments controls
   the normalizer and the weighted TV with no separate volume
   factor. The common-part coupling has mismatched marginals equal
   to the positive/negative density residuals, so
   \(2s^2+2G^2\) bounds the mismatch expectation by their weighted mass.
   Directions can be drawn with their exact marginal laws only after
   conditioning on their respective radii. This is a radius pairing
   and has no implication for gauge orientations or global source
   matching.

2. For a common mask chosen independently, each marginal at the
   two times is its own stationary law by the two exact macro
   kernels (the Wilson kernel is the specific R166 replacement, not
   a claim that it equals the complete redraw). \(Pu\) stays exactly
   the same pathwise as the held state. Therefore the held cross
   term uses only the incoming joining and the exact Gaussian
   conditional mean \(Qq_G\), since the Gaussian marginal kernel
   given the full incoming pair is \(Q\). \(u(X')-Pu(X')\) has
   squared norm exactly \(\langle u,(I-P)u\rangle\), whether or
   not the pair is jointly stationary; correct marginal stationarity
   suffices. Cauchy–Schwarz gives both innovation bounds, valid at
   any history for which the marginal assumptions at this step
   hold. R162 chart domination and Jensen pay the cross price
   \(a^{-2/5}a^{2/3}=a^{4/15}\) (up to polynomial-in-\(\beta\)
   factors) for the source modes on the already-defined slow band.
   Moving only the final noises while keeping the same incoming
   joining can therefore change only the energy-paid portion.
   This is not an obstruction to constructing an earlier alignment
   nor a lower bound on the slow D06 covariance.

Exact independent replays used author's Python blob
7baa26007f995e311c13ba9fdc82b8568c31d596 and Lean blob
80d91086c7614d2535daf54e31c8a6b04639884a. Python passes 432 paired
held/noise tests and 182 unequal radial common-part fixtures.
Strict Lean 4.36 within the actual mathlib workspace passes all four declarations, standard axioms only and no sorryAx. These are finite checks, not a proof of the continuum theory.
Accepted within these stated assumptions and limitations.
