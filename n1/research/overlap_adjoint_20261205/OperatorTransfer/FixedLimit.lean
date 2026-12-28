import ClosedCuts
import LocalBounds.BoostCover
import LocalBounds.OperatorTest

/-!
# No constant transfer in the norm limit of physical low passes

The bounded motion follows the motion construction in
SpectralRealization, now for an arbitrary Translations action.
BoostCover.fixed_limit uses translation continuity of an L1 kernel.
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

def bandAction (T : Translations H) : BoostCover.Motion H where
  act x := ((ContinuousLinearMap.mul ℂ (OpH)).flip (T.R x)).comp
    (ContinuousLinearMap.mul ℂ (OpH) (T.L x))
  cont := ((ContinuousLinearMap.mul ℂ (OpH)).flip.continuous.comp T.diffR.continuous).clm_comp
    ((ContinuousLinearMap.mul ℂ (OpH)).continuous.comp T.diffL.continuous)
  add x y V := by
    change T.orbit (T.orbit V y) x = T.orbit V (x+y)
    simp only [Translations.orbit,T.mulL,T.mulR,mul_assoc]
  norm x V := by
    refine le_antisymm (T.bound V x) ?_
    have h : T.orbit (T.orbit V x) (-x) = V := by
      have eq : T.orbit (T.orbit V x) (-x) = T.orbit V (-x+x) := by
        simp only [Translations.orbit,T.mulL,T.mulR,mul_assoc]
      rw [eq,neg_add_cancel,T.origin]
    exact (congrArg norm h.symm).trans_le (T.bound _ _)
  vectors x v w :=
    ⟨ContinuousLinearMap.adjoint (T.L x) v,T.R x w,fun V =>
      (ContinuousLinearMap.adjoint_inner_left (T.L x) (V (T.R x w)) v).symm⟩

include g in
theorem test_closed (he : 0 < e) {B : OpH} (hb : B ∈ closedCuts F e) (f : CompactTransfer) :
    operatorTest m e f B ∈ closedCuts F e := by
  refine cut_integral (offsetRead_integrable f (((m.tr e).orbit B) ∘ coordinates) 0
    (((m.tr e).differentiable B).continuous.comp coordinates.continuous)
    (fun x => (m.tr e).bound B _)) ?_
  intro x
  exact (closedCuts F e).smul_mem _ (cut_translate g he hb _)

include g in
theorem no_constant (cyclic : F.HilbertCyclic) (he : 0 < e)
    {B Z : OpH} (hb : B ∈ closedCuts F e)
    {R : ℕ → ℝ} (hr : ∀ j, 0 < R j) (hg : Tendsto R atTop atTop)
    (ht : Tendsto (fun j => unitCut.cut ((m.tr e).orbit B) (R j)) atTop (𝓝 Z)) :
    Z = 0 := by
  have h (j) : unitCut.cut ((m.tr e).orbit B) (R j) ∈ closedCuts F e := by
    rw [← UniformGradient.low_read (R j) (hr j).ne']
    exact test_closed g he hb _
  apply fixed_zero g cyclic he
    ((cut_closed F e).mem_of_tendsto ht (Eventually.of_forall h))
  intro x
  exact BoostCover.fixed_limit (bandAction (m.tr e)) unitCut B Z hr hg ht (coordinates x)

include g in
theorem geometric (cyclic : F.HilbertCyclic) (he : 0 < e)
    {B : OpH} (hb : B ∈ closedCuts F e)
    {R : ℕ → ℝ} (hr : ∀ j, 0 < R j) (hg : Tendsto R atTop atTop)
    {C q : ℝ} (hq : q < 1)
    (h : ∀ j, ‖unitCut.cut ((m.tr e).orbit B) (R j) -
      unitCut.cut ((m.tr e).orbit B) (R (j+1))‖ ≤ C * q^j) :
    Tendsto (fun j => unitCut.cut ((m.tr e).orbit B) (R j)) atTop (𝓝 0) ∧
    ∀ j, ‖unitCut.cut ((m.tr e).orbit B) (R j)‖ ≤ C * q^j / (1-q) := by
  let U := fun j => unitCut.cut ((m.tr e).orbit B) (R j)
  have h₀ (j) : dist (U j) (U (j+1)) ≤ C*q^j := by rw [dist_eq_norm]; exact h j
  obtain ⟨Z,hz⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric _ _ hq h₀)
  have h₁ := no_constant g cyclic he hb hr hg hz
  subst Z
  exact ⟨hz,fun j => by simpa using dist_le_of_le_geometric_of_tendsto _ _ hq h₀ hz j⟩

#print axioms XuGap.EnergyUnits.test_closed
#print axioms XuGap.EnergyUnits.no_constant
#print axioms XuGap.EnergyUnits.geometric
end EnergyUnits
end XuGap
