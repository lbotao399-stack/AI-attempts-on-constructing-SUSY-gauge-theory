import SelectedSector.ReadForms
import XuGap.OriginalU11CompactPointWard851

/-! A single decreasing heat sequence suffices for the reflected
matrix identity at every positive heat time, and linear identities
for the entire physical smearing operation. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}
variable [CompleteSpace H]
variable {V : Type} [AddCommGroup V] [Module ℂ V] {D : Variations S V}
variable {M N K : OriginalU06HeatFamily851 S}

theorem Match.reflected (h : Match D (boundary N) (boundary M).adj)
    (t : ℝ) (ht : 0 < t) (u v : H) :
    ⟪u,N.matrix t v⟫_ℂ = conj ⟪v,M.matrix t u⟫_ℂ := by
  rw [←originalU06Origin_heat851 N ht,←originalU06Origin_heat851 M ht]
  exact h.eq _ _

theorem sample_origin (M : OriginalU06HeatFamily851 S) (f : SpaceTest)
    (u v : S.resolution.smooth) :
    ⟪(u:H),(originalU06ActualSmear851 M f v:H)⟫_ℂ =
      ∫ x : Momentum, f x * originalU06Origin851 M (S.translate (-x) u) (S.translate (-x) v) :=
  originalU06ActualSmear_sample851 M f u v

theorem Match.add_smear (h : Match D (boundary K) ((boundary M).add (boundary N))) (f : SpaceTest) :
    originalU06ActualSmear851 K f = originalU06ActualSmear851 M f + originalU06ActualSmear851 N f := by
  have he (u v : S.resolution.smooth) : originalU06Origin851 K u v =
      originalU06Origin851 M u v + originalU06Origin851 N u v := h.eq u v
  apply LinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  change ⟪(u:H),(originalU06ActualSmear851 K f v:H)⟫_ℂ =
    ⟪(u:H),(originalU06ActualSmear851 M f v:H)+(originalU06ActualSmear851 N f v:H)⟫_ℂ
  rw [inner_add_right,sample_origin,sample_origin,sample_origin]
  simp_rw [he,mul_add]
  exact integral_add (originalU11PointRead_integrable851 S M f u v)
    (originalU11PointRead_integrable851 S N f u v)

theorem Match.smul_smear {c : ℂ} (h : Match D (boundary K) ((boundary M).scale c)) (f : SpaceTest) :
    originalU06ActualSmear851 K f = c • originalU06ActualSmear851 M f := by
  have he (u v : S.resolution.smooth) : originalU06Origin851 K u v =
      c * originalU06Origin851 M u v := h.eq u v
  apply LinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  change ⟪(u:H),(originalU06ActualSmear851 K f v:H)⟫_ℂ =
    ⟪(u:H),c • (originalU06ActualSmear851 M f v:H)⟫_ℂ
  rw [inner_smul_right,sample_origin,sample_origin,←integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun _ => by dsimp only; rw [he,mul_left_comm])

variable {J : Type} {Z : Finset J} {c : J → ℂ} {F : J → OriginalU06HeatFamily851 S}

theorem Match.combo (h : Match D (boundary M) (Reading.combine Z c (boundary ∘ F)))
    (u v : S.resolution.smooth) :
    originalU06Origin851 M u v = ∑ j ∈ Z, c j * originalU06Origin851 (F j) u v := by
  have he := h.eq u v
  simp only [Reading.combine,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul] at he
  exact he

theorem Match.combine_smear (h : Match D (boundary M) (Reading.combine Z c (boundary ∘ F)))
    (f : SpaceTest) :
    originalU06ActualSmear851 M f = ∑ j ∈ Z, c j • originalU06ActualSmear851 (F j) f := by
  apply LinearMap.ext
  intro v
  apply ext_inner_left ℂ
  intro u
  simp only [LinearMap.sum_apply,LinearMap.smul_apply,inner_sum,inner_smul_right]
  change ⟪(u:H),(originalU06ActualSmear851 M f v:H)⟫_ℂ =
    ∑ j ∈ Z, c j * ⟪(u:H),(originalU06ActualSmear851 (F j) f v:H)⟫_ℂ
  simp_rw [sample_origin,h.combo,Finset.mul_sum,←integral_const_mul]
  have hi (j : J) (_hj : j ∈ Z) :
      Integrable (fun x : Momentum => f x *
        (c j * originalU06Origin851 (F j) (S.translate (-x) u) (S.translate (-x) v))) := by
    simp_rw [mul_left_comm (f _) (c j)]
    exact (originalU11PointRead_integrable851 S (F j) f u v).const_mul (c j)
  rw [integral_finset_sum _ hi]
  apply Finset.sum_congr rfl
  intro j _
  apply integral_congr_ae
  filter_upwards with x
  exact mul_left_comm _ _ _

#print axioms XuGap.SelectedSector.Match.combo
#print axioms XuGap.SelectedSector.Match.combine_smear
#print axioms XuGap.SelectedSector.Match.reflected
#print axioms XuGap.SelectedSector.sample_origin
#print axioms XuGap.SelectedSector.Match.add_smear
#print axioms XuGap.SelectedSector.Match.smul_smear
end XuGap.SelectedSector
