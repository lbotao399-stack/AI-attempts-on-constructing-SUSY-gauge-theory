import VacuumMotion

/-!
# Local preparations and eventual commutation

The moving operator is even. The preparation can be any finite
complex linear combination of words, of either parity.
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

def remote (m : Motion s) (A W : Ops D) :=
  ∀ x : Momentum, ∀ᶠ j : ℕ in atTop,
    Commute (shifted m (coordinates (spaceRay j + x)) A) W

def centeredWords (F : Fields m t Λ) : Submodule ℂ (Ops D) where
  carrier := {A | ⟪s.Ω,A.act s.Ω⟫_ℂ = 0 ∧ ∀ w, remote m A (F.word w)}
  zero_mem' := by
    refine ⟨inner_zero_right _,fun w x => Eventually.of_forall fun j => ?_⟩
    simp [shifted]
  add_mem' := by
    rintro A B ⟨a,ha⟩ ⟨b,hb⟩
    constructor
    · change ⟪s.Ω,A.act s.Ω + B.act s.Ω⟫_ℂ = _
      rw [inner_add_right,a,b,zero_add]
    · intro w x
      filter_upwards [ha w x,hb w x] with j i k
      simpa only [shifted,mul_add,add_mul] using i.add_left k
  smul_mem' := by
    rintro c A ⟨a,ha⟩
    constructor
    · change ⟪s.Ω,c • A.act s.Ω⟫_ℂ = _
      rw [inner_smul_right,a,mul_zero]
    · intro w x
      filter_upwards [ha w x] with j i
      simpa only [shifted,mul_smul_comm,smul_mul_assoc] using i.smul_left c

include g in
theorem centered_shift (h : A ∈ centeredWords F) (x : Momentum) :
    shifted m (coordinates x) A ∈ centeredWords F := by
  refine ⟨?_,fun w y => ?_⟩
  · rw [shifted_form,show m.move (coordinates x) s.Ω = s.Ω from
      Subtype.ext (ground_fixed g _)]
    exact h.1
  · filter_upwards [h.2 w (y+x)] with j i
    rw [shift_shift,← map_add,add_assoc]
    exact i

theorem preparation {v : H} (hv : v ∈ Submodule.span ℂ (Set.range F.state))
    (h : A ∈ centeredWords F) :
    ∃ W : Ops D, remote m A W ∧ (W.act s.Ω : H) = v := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨w,rfl⟩ := hx
    exact ⟨F.word w,h.2 w,rfl⟩
  | zero =>
    exact ⟨0,fun _ => Eventually.of_forall (fun _ => Commute.zero_right _),rfl⟩
  | add u v _ _ hu hv =>
    obtain ⟨B,b,rfl⟩ := hu
    obtain ⟨C,c,rfl⟩ := hv
    refine ⟨B+C,?_,rfl⟩
    intro x
    filter_upwards [b x,c x] with j i k
    exact i.add_right k
  | smul z v _ hv =>
    obtain ⟨B,b,rfl⟩ := hv
    refine ⟨z • B,?_,rfl⟩
    intro x
    filter_upwards [b x] with j i
    exact i.smul_right z

#print axioms XuGap.EnergyUnits.centered_shift
#print axioms XuGap.EnergyUnits.preparation
end EnergyUnits
end XuGap
