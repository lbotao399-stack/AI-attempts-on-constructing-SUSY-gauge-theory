# Necessary sign correction to direct measured stationary scalar

This is a literal source error in the new explicit stationary scalar candidate, not a change in conventions. The earlier finite phase and rooted recovery proofs are unaffected as linear coefficient proofs, but they must be applied to the correctly signed measured scalar. No score change claimed.

## Exact source sign

`n1/research/native_referee_source_packet229_20261231/ActualOccupiedCountableRootLog432.lean`, blob `3f4e6d095b35111080b661e274a2ba6df7eb72b4`, explicitly states that the corrector resolvent is `(Gram−ζ)^−1` and that the minus sign in `actualRootLogPathCoeff` is the conversion to the Cauchy resolvent `(ζ−Gram)^−1`. Its `actualCompressionContourPoint` is ζ(t)=(lo+hi)/2+(hi/2) exp(2πit), and `actualCompressionContourSpeed` is (hi/2) exp(2πit)=ζ′(t)/(2πi). For 0<lo≤hi this circle is positively oriented, lies entirely in Re ζ>0, and contains the spectral interval [lo,hi]. In particular it encloses every eigenvalue of the actual positive Gram in that interval without crossing the principal logarithm cut.

For a scalar eigenvalue μ in this interval, the original definition yields

    −(1/2) ∫₀¹ log ζ(t) (μ−ζ(t))⁻¹ ζ′(t)/(2πi) dt
      = +(1/2) ∮ log ζ (ζ−μ)⁻¹ dζ/(2πi)
      = +(1/2) log μ.

After the full original path/Duhamel sum, each actual diagonal color trace is therefore the corresponding diagonal block of POSITIVE +1/2 log Gram. The complete trace is +log λ of the positive paired compression, as in original `overlap_occupied_determinant_dec24.md` (4). The factor −1/2 is not itself a negative physical logarithm: it already converts the opposite resolvent. This conclusion does not require cyclically moving a root. By analytic functional calculus the same local identity holds on the actual admitted complex wave disk with the original sharp continuation and same contour, once the actual resolvent sum is established.

## Candidate failure and exact repair

The explicit candidate `ActualExplicitStationaryMeasuredChronologyJan02.lean` at `08558168879549ef8156b1c7ff0df0631279eaf3` blob `a1016d9e593bf2bdbbefa091ee536da8fb07c1f9` called `actualExplicitStationaryNegativeLogRoot` but constructed its integrand as raw contour path coefficient MINUS identity contour path coefficient. That is the POSITIVE relative logarithm, not its negative. Its `measuredScalarRout2` adds the marked Hessian of that function to the rooted actual incoming scalar. The correct expression is

    actualExplicitStationaryNegativeLogRoot(B,o)
       = sum_{actual rooted path p assigned to o}
           (actualRootLogPathCoeff(identity, iso(p))
             − actualRootLogPathCoeff(raw B,p)).                     (1)

Equivalently multiply the original whole raw-minus-flat difference by −1. The actual raw/identity contour shape iso, actual parent restriction, one full trace per original compressed root, and the original stationary B and prior graph all stay unchanged. No second flat scalar is inserted. The separately evaluated positive scalar correction bank **must still** use raw-minus-flat Log in the positive density exponent. The sign repair is only in the measured stationary R numerator.

Why this matters even if uf is subsequently re-fit: the strict finite source `n1/research/native_actual_held_chart_six_row_stationary_PASS8_20261231/ActualStationaryScalarCompensationPath432.lean`, blob `7a8c2925d4068c4c471a2c49c0438bd59a2ce441`, gives the exact signed scalar compensation `R + Log + uf*(Scl−Jcl)`. The original old ordinary measurement explicitly states R_out=curvature lift of `[I_in(X0(B))−ell(B)]_2` (`B7ActualOldOrdinaryStationaryMeasuredFromPhysical432.lean` lines 53–70). The positive scalar remainder with incoming term included is Iout+Log+uf Scl−Iin. At degree two Scl=Jcl by the original same unit metric, so all uf terms cancel and the remainder is exactly R+Log−Iin. With the defective R=Iin+Log, it equals 2 Log, generically nonzero. A different choice of uf cannot fix this cancellation failure. With (1) the actual rooted stationary quadratic cancellation is restored, on the real contour and under the original true complete source convergence/finite Taylor recovery already specified.

For example one positive scalar Gram eigenvalue μ(b)=1+b² and flat μ(0)=1 gives relative positive Log=1/2 log(1+b²), whose ordinary quadratic coefficient is +1/2. The defective first-stage R=+1/2 b² gives regular residual +b², not zero; the correct R=−1/2 b² cancels. This illustrative diagonal contour is just an exact source-sign diagnostic, not the project's physical Gram or a counterexample to the original stationary construction.

The previous rooted covariance note's statement that the native contour formula `−1/2` is itself negative physical log must be read with the correction above; covariance and finite gradient/occurrence recovery are unchanged by multiplying this actual scalar function by −1. The physical finite phase moment proof is a linear statement about the signed input tensor and must use the repaired tensor before extracting candidateUf.
