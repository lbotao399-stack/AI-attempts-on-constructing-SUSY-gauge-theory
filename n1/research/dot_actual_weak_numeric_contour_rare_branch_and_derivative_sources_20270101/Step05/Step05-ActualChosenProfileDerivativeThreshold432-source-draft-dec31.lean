import OriginalActualChosenSeedSector851
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-! Literal original physical chosen profile derivative support.
Actual local physical chord is a continuous function of the fixed
moving chart. Finite derivative nonzero entails the SAME threshold
as the undifferentiated chosen sector, even if the value is zero.
No selector differentiation or quotient by original profile. -/
namespace XuGap.ActualChosenSeedSector851
open Filter Topology
noncomputable section
variable {E:Type}[NormedAddCommGroup E][NormedSpace ℝ E]

theorem actualSmallProfileDerivativeUpper432
    (χ:ℝ→ℝ)(a:ℝ)(ha:0<a)(hχ:∀z,4≤z→χ z=0)
    (r:E→ℝ)(x:E)(hr:ContinuousAt r x)(n:ℕ)
    (h:iteratedFDeriv ℝ n (fun z=>smallProfile χ a (r z)) x≠0):
    r x≤2*a:=by
  by_contra! hn
  have hev:∀ᶠ z in 𝓝 x,2*a<r z:=hr.eventually (Ioi_mem_nhds hn)
  have he:(fun z=>smallProfile χ a (r z))=ᶠ[𝓝 x](fun _:E=>(0:ℝ)):=by
    filter_upwards [hev] with z hz
    by_contra! hnz
    exact (not_le_of_gt hz) (actualSmallProfileUpper χ a (r z) ha hχ hnz)
  have hder:iteratedFDeriv ℝ n (fun z=>smallProfile χ a (r z)) x=
      iteratedFDeriv ℝ n (fun _:E=>(0:ℝ)) x:=
    (Filter.EventuallyEq.iteratedFDeriv ℝ he n).eq_of_nhds
  exact h (by simpa using hder)

theorem actualLargeProfileDerivativeLower432
    (χ:ℝ→ℝ)(a:ℝ)(ha:0<a)(hχ:∀z,0≤z→z≤1→χ z=1)
    (r:E→ℝ)(x:E)(hr:ContinuousAt r x)(hR:∀z,0≤r z)(n:ℕ)
    (h:iteratedFDeriv ℝ n (fun z=>largeProfile χ a (r z)) x≠0):
    a≤r x:=by
  by_contra! hn
  have hev:∀ᶠ z in 𝓝 x,r z<a:=hr.eventually (Iio_mem_nhds hn)
  have he:(fun z=>largeProfile χ a (r z))=ᶠ[𝓝 x](fun _:E=>(0:ℝ)):=by
    filter_upwards [hev] with z hz
    by_contra! hnz
    exact (not_le_of_gt hz) (actualLargeProfileLower χ a (r z) ha (hR z) hχ hnz)
  have hder:iteratedFDeriv ℝ n (fun z=>largeProfile χ a (r z)) x=
      iteratedFDeriv ℝ n (fun _:E=>(0:ℝ)) x:=
    (Filter.EventuallyEq.iteratedFDeriv ℝ he n).eq_of_nhds
  exact h (by simpa using hder)

end
end XuGap.ActualChosenSeedSector851
#print axioms XuGap.ActualChosenSeedSector851.actualSmallProfileDerivativeUpper432
#print axioms XuGap.ActualChosenSeedSector851.actualLargeProfileDerivativeLower432
