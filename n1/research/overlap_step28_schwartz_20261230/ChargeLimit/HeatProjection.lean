import ChargeLimit.HeatMoved

/-! The numerical infimum over compact differences is the true
ambient projection cost. This supplies the bounded vacuum rows. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

open Physical GNS
variable {K : Flow E} {A : Rows K} {r : ℝ}

namespace Reflected
variable (ha : Reflected A) (V : UnitEnd K)
include ha

lemma square_value (P : Formal) :
    GNS.square (A.data V.ends).moment P = ‖A.prepare V P‖^2 := by
  rw [GNS.square,← ha.gram_pair V]
  exact inner_self_eq_norm_sq (𝕜:=ℂ) _

theorem glb (P : Formal) :
    IsGLB (costs (A.data V.ends).moment P) (‖K.fixed.starProjection (A.prepare V P)‖^2) := by
  constructor
  · rintro _ ⟨d,hd,rfl⟩
    rw [ha.square_value V]
    have hb := pow_le_pow_left₀ (norm_nonneg _)
      (K.fixed.norm_starProjection_apply_le (A.prepare V (P-d))) 2
    have hz := K.fixed.starProjection_apply_eq_zero_iff.mpr (ha.differences_orthogonal V hd.2)
    rw [map_sub (A.prepare V),map_sub,hz,sub_zero] at hb
    rwa [map_sub]
  intro c hc
  rw [ha.projection V (ha.prepare_mem V P)]
  have he : (A.moved V : Set E) ⊆ {v : E | c ≤ ‖A.prepare V P - v‖^2} := by
    refine closure_minimal ?_ (isClosed_le continuous_const
      ((continuous_const.sub continuous_id).norm.pow 2))
    rintro _ ⟨d,hd,rfl⟩
    exact hc ⟨d,hd,by rw [ha.square_value V,map_sub]⟩
  exact he ((A.moved V).starProjection_apply_mem _)

theorem projection_cost (P : Formal) :
    fixedSquare (A.data V.ends).moment P = ‖K.fixed.starProjection (A.prepare V P)‖^2 :=
  (ha.glb V P).csInf_eq ⟨_,0,Submodule.zero_mem _,rfl⟩

theorem vacuum_bounds : VacuumBounds (A.data V.ends).moment := by
  intro w
  obtain ⟨C,hC,hb⟩ := ha.fixed_row V w
  refine ⟨C,hC,fun P => ?_⟩
  rw [ha.projection_cost V,ha.square_value V,← mul_pow,
    sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))]
  let v := A.prepare V (GNS.back w P)
  let x := K.fixed.starProjection v
  change ‖x‖ ≤ _
  by_cases hx : x = 0
  · rw [hx,norm_zero]
    exact mul_nonneg hC (norm_nonneg _)
  have hm : x ∈ K.fixed := K.fixed.starProjection_apply_mem _
  have hh := K.fixed.starProjection_inner_eq_zero v x hm
  rw [inner_sub_left] at hh
  have he : ⟪v,x⟫_ℂ = ⟪x,x⟫_ℂ := sub_eq_zero.mp hh
  have hu := hb P x hm
  change ‖⟪v,x⟫_ℂ‖ ≤ _ at hu
  rw [he,inner_self_eq_norm_sq_to_K,norm_pow,RCLike.norm_ofReal,abs_of_nonneg
    (norm_nonneg _),pow_two] at hu
  exact le_of_mul_le_mul_right hu (norm_pos_iff.mpr hx)

end Reflected

namespace Reads
variable {D : Data} {V : UnitEnd K}

theorem moments (h : Reads D A V.ends) (hd : LocalLinear D) :
    D.moment = (A.data V.ends).moment := by
  funext w
  exact (h.agrees V.strong hd w.length).moment w

theorem hilbert (h : Reads D A V.ends) (hd : LocalLinear D) (ha : Reflected A) :
    Reconstruction.Envelope D ∧ Positive (entry D.moment) ∧ VacuumBounds D.moment := by
  rw [h.moments hd]
  exact ⟨h.envelope V.strong hd,ha.positive V,ha.vacuum_bounds V⟩

end Reads
end ChargeLimit.Heat
