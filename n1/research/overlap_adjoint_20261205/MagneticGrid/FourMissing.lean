import ColumnRank

/-!
# From the opposite lower bound to the four missing plus columns

Projecting the occupied subspace onto plus is bounded below. Its
orthogonal complement within plus consists exactly of the missing
columns. A second use of the projection estimate controls the reduced
inverse, with no choice of eigenbasis.
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Submodule Module
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

def plusRead (P F : Submodule ℂ E) : F →ₗ[ℂ] E :=
  P.subtype.comp (P.orthogonalProjection.toLinearMap.comp F.subtype)

theorem plusRead_apply (P F : Submodule ℂ E) (u : F) :
    plusRead P F u = (P.orthogonalProjection u : E) := rfl

theorem read_lower (P F : Submodule ℂ E) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hm : ∀ w ∈ Pᗮ, c * ‖w‖ ≤ ‖Fᗮ.orthogonalProjection w‖) (v : F) :
    c / 2 * ‖(v:E)‖ ≤ ‖plusRead P F v‖ := by
  let w := (Pᗮ.orthogonalProjection v : E)
  have hw : w ∈ Pᗮ := (Pᗮ.orthogonalProjection v).prop
  have he : plusRead P F v + w = (v:E) :=
    P.orthogonalProjection_add_orthogonalProjection_orthogonal v
  have hk : Fᗮ.orthogonalProjection (plusRead P F v + w) = 0 := by
    rw [he]
    exact orthogonalProjection_eq_zero_iff.mpr (F.le_orthogonal_orthogonal v.prop)
  rw [map_add, add_eq_zero_iff_eq_neg] at hk
  have h := projection_contraction Fᗮ (plusRead P F v)
  rw [hk, norm_neg] at h
  have ha := norm_add_le (plusRead P F v) w
  rw [he] at ha
  linarith only [(hm w hw).trans h, mul_le_mul_of_nonneg_left ha hc.le,
    mul_le_mul_of_nonneg_right hc' (norm_nonneg (plusRead P F v))]

theorem read_injective (P F : Submodule ℂ E) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hm : ∀ w ∈ Pᗮ, c * ‖w‖ ≤ ‖Fᗮ.orthogonalProjection w‖) :
    Function.Injective (plusRead P F) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  have h := read_lower P F hc hc' hm v
  rw [hv,norm_zero] at h
  exact Subtype.ext (norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h (by positivity)))

theorem read_complement (P F : Submodule ℂ E) :
    (LinearMap.range (plusRead P F))ᗮ ⊓ P = Fᗮ ⊓ P := by
  ext u
  simp only [mem_inf, mem_orthogonal]
  constructor
  · rintro ⟨h,hp⟩
    refine ⟨?_, hp⟩
    intro v hv
    have a := h _ (LinearMap.mem_range_self (plusRead P F) ⟨v,hv⟩)
    rw [plusRead_apply,P.inner_orthogonalProjection_left_eq_right,
      orthogonalProjection_eq_self_iff.mpr hp] at a
    exact a
  · rintro ⟨h,hp⟩
    refine ⟨?_,hp⟩
    rintro _ ⟨v,rfl⟩
    rw [plusRead_apply,P.inner_orthogonalProjection_left_eq_right,
      orthogonalProjection_eq_self_iff.mpr hp]
    exact h _ v.prop

theorem read_into (P F : Submodule ℂ E) : LinearMap.range (plusRead P F) ≤ P := by
  rintro _ ⟨v,rfl⟩
  exact (P.orthogonalProjection v).prop

theorem read_range (P F : Submodule ℂ E) :
    LinearMap.range (plusRead P F) = (Fᗮ ⊓ P)ᗮ ⊓ P := by
  let V := LinearMap.range (plusRead P F)
  have hp : V ≤ P := read_into P F
  have h := finrank_add_inf_finrank_orthogonal hp
  rw [show Vᗮ ⊓ P = Fᗮ ⊓ P from read_complement P F] at h
  apply Submodule.eq_of_le_of_finrank_eq
  · rw [← read_complement P F]
    exact le_inf (V.le_orthogonal_orthogonal.trans (orthogonal_le inf_le_left)) hp
  · have e := finrank_add_inf_finrank_orthogonal (show Fᗮ ⊓ P ≤ P from inf_le_right)
    change finrank ℂ V = _
    omega

theorem four_missing (P F : Submodule ℂ E) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hm : ∀ w ∈ Pᗮ, c * ‖w‖ ≤ ‖Fᗮ.orthogonalProjection w‖)
    (count : finrank ℂ F + 4 = finrank ℂ P) :
    finrank ℂ ↥(Fᗮ ⊓ P) = 4 := by
  have h := finrank_add_inf_finrank_orthogonal (read_into P F)
  rw [read_complement] at h
  have b := (plusRead P F).finrank_range_add_finrank_ker
  rw [LinearMap.ker_eq_bot.mpr (read_injective P F hc hc' hm), finrank_bot] at b
  omega

theorem reduced_lower (P F : Submodule ℂ E) {c : ℝ} (hc : 0 < c) (hc' : c ≤ 1)
    (hm : ∀ w ∈ Pᗮ, c * ‖w‖ ≤ ‖Fᗮ.orthogonalProjection w‖)
    (u : E) (hu : u ∈ (Fᗮ ⊓ P)ᗮ ⊓ P) :
    c / 2 * ‖u‖ ≤ ‖F.orthogonalProjection u‖ := by
  rw [← read_range] at hu
  obtain ⟨v,rfl⟩ := hu
  by_cases hz : v = 0
  · simp [hz]
  have ne : (v:E) ≠ 0 := by exact_mod_cast hz
  have h := projection_inner F (x := plusRead P F v) v.prop
  have e : ⟪plusRead P F v,v.val⟫_ℂ = ⟪plusRead P F v,plusRead P F v⟫_ℂ := by
    have m := read_into P F (LinearMap.mem_range_self (plusRead P F) v)
    have a := P.inner_orthogonalProjection_left_eq_right (plusRead P F v) v
    rw [orthogonalProjection_eq_self_iff.mpr m] at a
    exact a
  rw [e, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _)] at h
  apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr ne)
  linarith only [h, mul_le_mul_of_nonneg_right (read_lower P F hc hc' hm v)
    (norm_nonneg (plusRead P F v))]

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.plusRead_apply
#print axioms XuGap.MagneticGrid.read_lower
#print axioms XuGap.MagneticGrid.read_injective
#print axioms XuGap.MagneticGrid.read_complement
#print axioms XuGap.MagneticGrid.read_into
#print axioms XuGap.MagneticGrid.read_range
#print axioms XuGap.MagneticGrid.four_missing
#print axioms XuGap.MagneticGrid.reduced_lower
