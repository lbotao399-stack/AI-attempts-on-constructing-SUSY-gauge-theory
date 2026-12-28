import TrialFamily

/-!
# The two actual trial spaces for an unperturbed occupied projection
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Submodule Module
open XuGap.ActualFiniteSU2OverlapU01 (Site Config Op)
variable {n : ℕ}

def plusProjection (n : ℕ) : Fields n →ₗ[ℂ] Fields n :=
  (physicalPlus n).subtype.comp (physicalPlus n).orthogonalProjection.toLinearMap

def bandDirac (M : Op n) : Fields n →ₗ[ℂ] Fields n :=
  ((physicalPlus n).reflection.toLinearEquiv.toLinearMap).comp
    (onFields M - (LinearMap.id - plusProjection n))

theorem band_action (M : Op n) (x : Fields n) :
    bandDirac M x = (physicalPlus n).reflection (onFields M x - (x - plusProjection n x)) :=
  rfl

theorem literal_dirac (M : Op n) (x : Fields n) :
    bandDirac M x = plusProjection n (onFields M x) +
      ((x - onFields M x) - plusProjection n (x - onFields M x)) := by
  have p : plusProjection n (plusProjection n x) = plusProjection n x :=
    orthogonalProjection_eq_self_iff.mpr ((physicalPlus n).orthogonalProjection x).property
  rw [band_action,Submodule.reflection_apply]
  change 2 • plusProjection n (onFields M x - (x - plusProjection n x)) - _ = _
  simp only [map_sub,p,two_smul]
  abel

theorem band_plus (M : Op n) (u : Fields n) (h : u ∈ physicalPlus n) :
    ‖bandDirac M u‖ = ‖onFields M u‖ := by
  have p : plusProjection n u = u := orthogonalProjection_eq_self_iff.mpr h
  rw [band_action,LinearIsometryEquiv.norm_map,p,sub_self,sub_zero]

theorem band_minus (M : Op n) (u : Fields n) (h : u ∈ (physicalPlus n)ᗮ) :
    ‖bandDirac M u‖ = ‖u - onFields M u‖ := by
  have p : plusProjection n u = 0 :=
    congrArg Subtype.val (orthogonalProjection_eq_zero_iff.mpr h)
  rw [band_action,LinearIsometryEquiv.norm_map,p,sub_zero,norm_sub_rev]

def transported [NeZero n] (M : Op n) (k : ℕ) (B : ℝ) : Prop :=
  ∀ u, ‖bandDirac M u - word k (seam (reference 0 n)) (asSite u)‖ ≤
    B*(n:ℝ)⁻¹^2*‖u‖

theorem both_trials (B : ℝ) (hb : 0 ≤ B) :
    ∃ (N : ℕ) (D : ℝ), 0 < D ∧ ∀ (n : ℕ) [NeZero n], N ≤ n →
      finrank ℂ (trialPlus n) = 6 ∧ finrank ℂ (trialMinus n) = 2 ∧
      ∀ (M : Op n) (k : ℕ), transported M k B →
        (∀ u ∈ trialPlus n, ‖onFields M u‖ ≤ D*(n:ℝ)⁻¹^2*‖u‖) ∧
        (∀ u ∈ trialMinus n, ‖u - onFields M u‖ ≤ D*(n:ℝ)⁻¹^2*‖u‖) := by
  obtain ⟨N,d,hd,p⟩ := trial_family (v:=preferred) preferred_test preferred_gram B hb
  obtain ⟨L,e,he,q⟩ := trial_family (v:=oppositeColumn) opposite_test opposite_gram B hb
  refine ⟨max N L,max d e,hd.trans_le (le_max_left _ _),?_⟩
  intro n _ t
  obtain ⟨six,a⟩ := p n ((le_max_left _ _).trans t)
  obtain ⟨two,b⟩ := q n ((le_max_right _ _).trans t)
  have h : Fintype.card Preferred = 6 := by simp [Preferred,Residue]
  refine ⟨six.trans h,two.trans (Fintype.card_fin _),?_⟩
  intro M k approx
  constructor
  · intro u hu
    rw [←band_plus M u (trial_plus n hu)]
    exact (a k (bandDirac M) (fun v _ => approx v) _ hu).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
        (norm_nonneg _))
  · intro u hu
    rw [←band_minus M u (trial_minus n hu)]
    exact (b k (bandDirac M) (fun v _ => approx v) _ hu).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
        (norm_nonneg _))

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.band_action
#print axioms XuGap.MagneticGrid.literal_dirac
#print axioms XuGap.MagneticGrid.band_plus
#print axioms XuGap.MagneticGrid.band_minus
#print axioms XuGap.MagneticGrid.both_trials
