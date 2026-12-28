import FarCut

/-!
# Norm closure of the centered cuts

Take the linear space of cuts of centered, eventually commuting
operators, then the norm closure. This is stable under integration
of its elements. No linearity of ExcludesConstant is presumed.
-/
noncomputable section
open MeasureTheory Real Set Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
namespace EnergyUnits
open Continuum

set_option maxHeartbeats 1150000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5200

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s}
    {r c e : ℝ}
local notation "OpH" => H →L[ℂ] H

open Compose
variable {Λ S : Type*} [AddCommGroup S] [Module ℝ S] {t : Tests S}
    {F : Fields m t Λ} {A : Ops D} (g : Generators m)

def closedCuts (F : Fields m t Λ) (e : ℝ) : Submodule ℂ (H →L[ℂ] H) :=
  ((centeredWords F).map (cutAt s e)).topologicalClosure

theorem cut_closed (F : Fields m t Λ) (e : ℝ) : IsClosed (closedCuts F e : Set OpH) :=
  isClosed_closure

theorem cut_mem_closed (h : A ∈ centeredWords F) (e : ℝ) : cutAt s e A ∈ closedCuts F e :=
  subset_closure (show cutAt s e A ∈ (centeredWords F).map (cutAt s e) from ⟨A,h,rfl⟩)

include g in
theorem cut_translate (he : 0 < e) {B : OpH} (h : B ∈ closedCuts F e) (x : Momentum) :
    (m.tr e).orbit B (coordinates x) ∈ closedCuts F e := by
  apply closure_minimal (s := ((centeredWords F).map (cutAt s e) : Set OpH))
    (t := {D : OpH | (m.tr e).orbit D (coordinates x) ∈ closedCuts F e})
    _ ((cut_closed F e).preimage
      (show Continuous (fun D : OpH => (m.tr e).orbit D (coordinates x)) from
        (continuous_const.mul continuous_id).mul continuous_const)) h
  rintro _ ⟨W,hw,rfl⟩
  change (m.tr e).orbit (cutAt s e W) (coordinates x) ∈ closedCuts F e
  rw [← cut_shift m he]
  exact cut_mem_closed (centered_shift g hw x) e

theorem cut_integral {U : Momentum → OpH} (hi : Integrable U)
    (h : ∀ x, U x ∈ closedCuts F e) : (∫ x, U x) ∈ closedCuts F e := by
  let N := closedCuts F e
  letI : IsClosed (N : Set OpH) := cut_closed F e
  let q : OpH →L[ℂ] (OpH ⧸ N) := N.mkQ.mkContinuous 1 fun v => by
    rw [one_mul]
    exact Submodule.Quotient.norm_mk_le N v
  have eq : ∀ x, q (U x) = 0 := fun x => Submodule.Quotient.mk_eq_zero N |>.mpr (h x)
  apply (Submodule.Quotient.mk_eq_zero N).mp
  change q _ = 0
  rw [← q.integral_comp_comm hi]
  simp only [eq,integral_zero]

include g in
theorem excludes_closed (cyclic : F.HilbertCyclic) (he : 0 < e)
    {B : OpH} (hb : B ∈ closedCuts F e) (u v : H) :
    ExcludesConstant (fun x => ⟪u,(m.tr e).orbit B (coordinates x) v⟫_ℂ) := by
  change B ∈ closure ((centeredWords F).map (cutAt s e) : Set OpH) at hb
  obtain ⟨b,hb,ht⟩ := mem_closure_iff_seq_limit.mp hb
  have h₀ (j) : ExcludesConstant (fun x => ⟪u,(m.tr e).orbit (b j) (coordinates x) v⟫_ℂ) := by
    obtain ⟨W,hw,hv⟩ := hb j
    rw [← hv]
    exact excludes_cut g cyclic hw he u v
  refine ExcludesConstant.limit h₀ (δ := fun j => ‖u‖ * (‖b j - B‖ * ‖v‖))
    (by simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp ht).mul_const ‖v‖).const_mul ‖u‖) ?_
  intro j x
  rw [← inner_sub_right,← ContinuousLinearMap.sub_apply,
    show (m.tr e).orbit (b j) (coordinates x) - (m.tr e).orbit B (coordinates x) =
      (m.tr e).orbit (b j - B) (coordinates x) from by simp [Translations.orbit,mul_sub,sub_mul]]
  exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
    (ContinuousLinearMap.le_of_opNorm_le _ ((m.tr e).bound _ _) _) (norm_nonneg _))

include g in
theorem fixed_zero (cyclic : F.HilbertCyclic) (he : 0 < e)
    {B : OpH} (hb : B ∈ closedCuts F e)
    (fixed : ∀ x, (m.tr e).orbit B (coordinates x) = B) : B = 0 := by
  ext v
  apply ext_inner_left ℂ
  intro u
  have h := excludes_closed g cyclic he hb u v ⟪u,B v⟫_ℂ 0 (by simp [fixed])
  rw [ContinuousLinearMap.zero_apply,inner_zero_right]
  exact norm_le_zero_iff.mp h

#print axioms XuGap.EnergyUnits.cut_closed
#print axioms XuGap.EnergyUnits.cut_mem_closed
#print axioms XuGap.EnergyUnits.cut_translate
#print axioms XuGap.EnergyUnits.cut_integral
#print axioms XuGap.EnergyUnits.excludes_closed
#print axioms XuGap.EnergyUnits.fixed_zero
end EnergyUnits
end XuGap
