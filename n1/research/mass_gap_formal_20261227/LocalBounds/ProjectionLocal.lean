import LocalBounds.Affiliated
import LocalBounds.ComplexTests

/-!
# Locality of the actual complexified projected component

Real and imaginary tests are both in the inner diamond of radius 2r.
The third radius r is reserved for time smoothing the commutant.
Evenness follows from the unprojected stress and axial labels.
-/
noncomputable section
open Set
open scoped InnerProductSpace
namespace XuGap
open Compose
open Continuum (Motion Generators Fields Currents Charges Ops hookTests)

set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4500
local notation "Test" => SchwartzMap Momentum ℂ

variable {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Continuum.Sector D} {m : Motion s} {g : Generators m}
    {F : Fields m hookTests Λ} (C : Currents F) (q : Charges g F.grade)

private def gradingDefect (F : Fields m hookTests Λ) : Ops D →ₗ[ℝ] Module.End ℂ D :=
  (Hook.bracket F.grade.core).comp ((Continuum.algebra D).val.toLinearMap.restrictScalars ℝ)

private theorem parity_read {a : Λ} (he : F.parity a = false) :
    ((gradingDefect F).comp (F.read a)).comp Hook.compactTests.subtype =
      (0 : Hook.Read (Module.End ℂ D)).comp Hook.compactTests.subtype := by
  apply LinearMap.ext
  intro u
  change (F.read a u.val).act * F.grade.core - F.grade.core * (F.read a u.val).act = 0
  apply sub_eq_zero.mpr
  rw [F.read_eq a (show u.val ∈ hookTests.compact from u.property)]
  have h := F.homogeneous a ⟨u.val,u.property⟩
  rw [he,Continuum.sign,if_neg (by decide : ¬ (false = true)),one_smul] at h
  exact h.symm

theorem Compose.project_even (c : ℝ) (i : Hook.Index) {f : Hook.S} (hf : f ∈ hookTests.compact) :
    Commute F.grade.core (C.Z c i f).act := by
  have h : Hook.Compact (Currents.single i f) := by
    intro u v w
    unfold Currents.single
    split
    · exact hf
    · exact (HasCompactSupport.zero : HasCompactSupport (0 : Spacetime → ℝ))
  have eq : gradingDefect F (C.Z c i f) = 0 := by
    refine (Hook.field_map (gradingDefect F) C.T C.J c (Currents.single i f)).trans ?_
    refine (Hook.field_congr (T' := fun _ _ => 0) (J' := fun _ => 0)
      (fun j k => parity_read (C.evenT j k)) (fun j => parity_read (C.evenJ j)) c h).trans ?_
    simp [Hook.field,Hook.dual]
  change (C.Z c i f).act * F.grade.core - F.grade.core * (C.Z c i f).act = 0 at eq
  exact (sub_eq_zero.mp eq).symm

include q in
theorem Compose.complex_local (c : ℝ) (i : Hook.Index) {r : ℝ} (hr : 0 < r) (f : Test)
    (hf : tsupport (⇑f) ⊆ Metric.ball 0 r) :
    local_smear F (diamond 0 (3*r)) (complexField (C.Z c i) f) := by
  have compact : HasCompactSupport (⇑f) :=
    (isCompact_closedBall (0:Momentum) r).of_isClosed_subset (isClosed_tsupport _)
      (hf.trans Metric.ball_subset_closedBall)
  have h (ℓ : ℂ →L[ℝ] ℝ) : C.Z c i (testPart ℓ f) ∈ localPoly F (diamond 0 (2*r)) :=
    real_to_poly F (C.component_local
      ⟨part_compact ℓ compact,(part_support ℓ f).trans (open_room hf)⟩ c i)
  have mem : complexField (C.Z c i) f ∈ localPoly F (diamond 0 (2*r)) :=
    (localPoly F _).add_mem (h _) ((localPoly F _).smul_mem (h Complex.imCLM) Complex.I)
  refine Or.inr ⟨?_,fun L comm => polynomial_graph F q (by linarith : 2*r < 3*r) mem comm⟩
  have h₁ := project_even C c i (part_compact Complex.reCLM compact)
  have h₂ := project_even C c i (part_compact Complex.imCLM compact)
  change Commute F.grade.core
    ((C.Z c i (testPart Complex.reCLM f)).act + Complex.I • (C.Z c i (testPart Complex.imCLM f)).act)
  exact h₁.add_right (h₂.smul_right _)

#print axioms XuGap.Compose.project_even
#print axioms XuGap.Compose.complex_local
end XuGap
