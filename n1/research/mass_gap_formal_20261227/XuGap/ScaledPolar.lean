import XuGap.LocalOddFamily

/-!
# The two physical supercharges in the units of the separation
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal SchwartzMap
namespace XuGap

variable {H L ι : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] {S : JointSpectrum H}
    {X : ContinuumSector S L ι} {e : GapScale} {m : ℕ} {C : ℝ}
    {Y : ℕ → H →L[ℂ] H} {f : ContDiffBump (0:ℝ)}

variable (X : ContinuumSector S L ι) (e : GapScale)
    (u : WeylPair) {E : ℝ} (he : 0 < E) (hu : spinRay u 0 = 1)

omit [CompleteSpace H] in
theorem JointSpectrum.rescale_ray (S : JointSpectrum H) (E : ℝ) :
    rayMomentum (S.rescale e) E u =
      (↑((e:ℝ)⁻¹) : ℂ) • rayMomentum S ((e:ℝ)*E) u := by
  rw [← JointSpectrum.ray_read,← JointSpectrum.ray_read,
    ← S.scale _ (rayMultiplier_symbol _ _).1]
  apply S.congr ((rayMultiplier_symbol E u).1.rescale e) ((rayMultiplier_symbol _ _).1.scale _)
  intro p hp
  rw [(rayMultiplier_symbol E u).2 _ (rescaled_future e p hp),
    (rayMultiplier_symbol _ u).2 _ hp]
  have hk : energySymbol E (rescaledMomentum e p) = energySymbol ((e:ℝ)*E) p := by
    simp [energySymbol,rescaledMomentum,div_le_iff₀ e.property.1,mul_comm E]
  rw [hk,rescaled_scalar,map_smul,real_inner_smul_left,Complex.ofReal_mul,mul_assoc]

def ContinuumSector.scaledQ (E : ℝ) :=
  (↑(Real.sqrt (e:ℝ)⁻¹) : ℂ) • X.rayQ u ((e:ℝ)*E)

def ContinuumSector.scaledBar (E : ℝ) :=
  (↑(Real.sqrt (e:ℝ)⁻¹) : ℂ) • X.rayBar u ((e:ℝ)*E)

include he in
theorem ContinuumSector.scaled_mixed :
    X.scaledQ e u E * X.scaledBar e u E + X.scaledBar e u E * X.scaledQ e u E =
      (2:ℂ) • rayMomentum (S.rescale e) E u := by
  have hd := mul_pos e.property.1 he
  have k : (↑(Real.sqrt (e:ℝ)⁻¹) : ℂ) * (↑(Real.sqrt (e:ℝ)⁻¹) : ℂ) = ↑((e:ℝ)⁻¹) := by
    rw [← Complex.ofReal_mul,← sq,Real.sq_sqrt (inv_nonneg.mpr e.property.1.le)]
  simp only [ContinuumSector.scaledQ,ContinuumSector.scaledBar,smul_mul_assoc,mul_smul_comm,
    ← smul_add,smul_smul,k,X.polar_mixed u hd,S.rescale_ray e u]
  rw [mul_comm]

include he hu in
theorem ContinuumSector.scaled_bound :
    ‖X.scaledQ e u E‖ ≤ 2*Real.sqrt E ∧ ‖X.scaledBar e u E‖ ≤ 2*Real.sqrt E := by
  have hp := e.property.1
  have h (A : H →L[ℂ] H) (ha : ‖A‖ ≤ 2 * Real.sqrt ((e:ℝ)*E)) :
      ‖(↑(Real.sqrt (e:ℝ)⁻¹) : ℂ) • A‖ ≤ 2*Real.sqrt E := by
    rw [show ‖(↑(Real.sqrt (e:ℝ)⁻¹) : ℂ) • A‖ = ‖(↑(Real.sqrt (e:ℝ)⁻¹) : ℂ)‖ * ‖A‖ from
      norm_smul (↑(Real.sqrt (e:ℝ)⁻¹) : ℂ) A,Complex.norm_real,Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    refine (mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg _)).trans_eq ?_
    rw [mul_left_comm,← Real.sqrt_mul (inv_nonneg.mpr hp.le),inv_mul_cancel_left₀ hp.ne']
  have hq := X.polar_cost u hu (mul_pos hp he)
  exact ⟨h _ hq.1,h _ hq.2⟩

include he in
theorem ContinuumSector.scaled_zero :
    X.scaledQ e u E X.fields.vacuum = 0 ∧ X.scaledBar e u E X.fields.vacuum = 0 := by
  have h := X.polar_zero u (mul_pos e.property.1 he)
  simp only [ContinuumSector.scaledQ,ContinuumSector.scaledBar,ContinuousLinearMap.smul_apply,
    h.1,h.2,smul_zero,and_self]

include he in
theorem ContinuumSector.scaled_inter :
    Commute (S.interiorCut ((e:ℝ)*E)) (X.scaledQ e u E) ∧
    Commute (S.interiorCut ((e:ℝ)*E)) (X.scaledBar e u E) := by
  have h := X.polar_inter u (mul_pos e.property.1 he)
  simp only [Commute,SemiconjBy,ContinuumSector.scaledQ,ContinuumSector.scaledBar,
    mul_smul_comm,smul_mul_assoc,h.1.eq,h.2.eq,and_self]

#print axioms XuGap.JointSpectrum.rescale_ray
#print axioms XuGap.ContinuumSector.scaled_mixed
#print axioms XuGap.ContinuumSector.scaled_bound
#print axioms XuGap.ContinuumSector.scaled_zero
#print axioms XuGap.ContinuumSector.scaled_inter

end XuGap
