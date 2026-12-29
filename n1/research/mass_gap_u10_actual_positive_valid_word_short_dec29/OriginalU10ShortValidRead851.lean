import XuGap.OriginalU10SlabOSRead851
import XuGap.OriginalU10ShortSlabWord851
namespace XuGap.NativeSchwartz
noncomputable section
open scoped InnerProductSpace
variable {H V W:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [AddCommGroup V] [Module ℂ V]
 (S:JointSpectrum H) (R:V→ₗ[ℂ]H) (hDense:Dense (↑(LinearMap.range R):Set H))
 (vac:H) (unit:V) (hVac:R unit=vac)
 (O:ℕ→H→L[ℂ]H) (A B:ℕ→Module.End ℂ V)
 (hRead:∀ q u v,⟪R u,O q (R v)⟫_ℂ=⟪R u,R (A q v)⟫_ℂ)
 (hAdj:∀ q u v,⟪R (A q u),R v⟫_ℂ=⟪R u,R (B q v)⟫_ℂ)
 (heat:ℝ→Module.End ℂ V)
 (hHeat:∀ t:ℝ,0≤t→∀ v:V,S.read (actualPhysicalHeatSymbol t) (R v)=R (heat t v))
 (scale:ℕ→ℝ)(hscale:∀ q,0≤scale q)
 (ε:ℝ) (normAtom:ℕ→OriginalU10ShortAtom851→W) (ω:List W→ℂ)
 (hTwo:∀ q,⟪R (A q unit),R (A q unit)⟫_ℂ=ω (originalU10ShortTwoWord851.map (normAtom q)))
 (hFour:∀ q T:ℕ,⟪R (heat ((T:ℝ)*scale q) (B q (A q unit))),
    R (heat ((T:ℝ)*scale q) (B q (A q unit)))⟫_ℂ=
      ω ((originalU10ShortFourWord851 ε (T:ℝ)).map (normAtom q)))
include hDense hVac hRead hTwo in
omit [CompleteSpace H] in
/-- Only the actual positive-time single prepended slab state is read.
No raw OS vector or Gram identity for arbitrary negative-time words. -/
theorem originalU10ShortValidTwoRead851 (q:ℕ):
    ‖O q vac‖^2=(ω (originalU10ShortTwoWord851.map (normAtom q))).re:=by
  rw [←hVac,originalU10SlabOSTwo851 R hDense (O q) (A q) (hRead q),hTwo]
include hDense hVac hRead hAdj hHeat hscale hFour in
/-- Only the true separated positive two-slab word and its positive
fixed-T heat shift are read before reflection. This avoids overstrong
all-list / negative-time OS Gram assumptions. -/
theorem originalU10ShortValidFourRead851 (q T:ℕ):
    ‖S.read (actualPhysicalHeatSymbol ((T:ℝ)*scale q))
      (ContinuousLinearMap.adjoint (O q) (O q vac))‖^2=
      (ω ((originalU10ShortFourWord851 ε (T:ℝ)).map (normAtom q))).re:=by
  rw [←hVac,originalU10SlabOSFour851 R hDense (O q) (A q) (B q) (hRead q) (hAdj q)
    S heat hHeat _ _ (mul_nonneg (Nat.cast_nonneg T) (hscale q)),hFour]
#print axioms originalU10ShortValidTwoRead851
#print axioms originalU10ShortValidFourRead851
end
end XuGap.NativeSchwartz
