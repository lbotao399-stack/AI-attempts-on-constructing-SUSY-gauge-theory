import ActualFirstOldComponentRadius432

/-! Same original actual input radius; the true forward slot
contraction allows arbitrary-degree incoming K at smaller rho.
No differentiation through its held branch. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo XuGap.ActualExteriorCoefficientRead851
open scoped BigOperators

theorem actualFirstInputExteriorRadius_mono432
    {T:Type}[Fintype T][LinearOrder T](ρ h:ℝ)(hρ:0≤ρ)(hRh:ρ≤h)
    (F:ExteriorAlgebra ℂ (T→₀ℂ)):
    actualInputExteriorRadius ρ F≤actualInputExteriorRadius h F:=by
  unfold actualInputExteriorRadius
  apply Finset.sum_le_sum
  intro I _
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hρ hRh _) (norm_nonneg _)

theorem actualFirstOldFactorContractedRadius432
    {N:ℕ+}(h s b:ℝ)(hh:0<h)(hs:0≤s)(hb:0≤b)
    (hr:s+2*(Real.sqrt b/h)≤1)
    (α:ℂ)(old:InheritedPhysicalExt N)(Klist:List (InheritedPhysicalExt N))
    (hold:old=α • Klist.prod):
    actualInputExteriorRadius (h*(s+2*(Real.sqrt b/h))) old≤
      ‖α‖*(Klist.map (actualInputExteriorRadius h)).prod:=by
  let ρ:=h*(s+2*(Real.sqrt b/h))
  have hρ:0≤ρ:=by dsimp [ρ]; positivity
  have hρh:ρ≤h:=by
    dsimp [ρ]
    calc
      _≤h*1:=mul_le_mul_of_nonneg_left hr hh.le
      _=_:=mul_one _
  exact (actualFirstInputExteriorRadius_mono432 ρ h hρ hρh old).trans
    (actualFirstOldFactorRadius_cap432 h hh.le α old Klist hold)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstOldFactorContractedRadius432
