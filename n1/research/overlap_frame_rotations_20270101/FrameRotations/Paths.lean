import FrameRotations.Average

/-! Finite polynomial expansions in an arbitrary complex vector space. No topology or dimension bound is imposed on the ambient algebra. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
namespace FrameRotations

variable {U W : Type*} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]

inductive RotPol : (G → U) → Prop
  | const (v : U) : RotPol (fun _ => v)
  | add {f h : G → U} : RotPol f → RotPol h → RotPol (fun g => f g + h g)
  | scale {p : G → ℂ} {f : G → U} : Pol p → RotPol f → RotPol (fun g => p g • f g)

theorem RotPol.linear {f : G → U} (h : RotPol f) (l : U →ₗ[ℂ] W) :
    RotPol (fun g => l (f g)) := by
  induction h with
  | const => exact .const _
  | add _ _ i j => simp only [map_add]; exact i.add j
  | scale a _ i => simp only [map_smul]; exact .scale a i

theorem RotPol.scalar {f : G → U} (h : RotPol f) (l : U →ₗ[ℂ] ℂ) :
    Pol fun g => l (f g) := by
  induction h with
  | const => exact .const _
  | add _ _ i j => simp only [map_add]; exact i.add j
  | scale a _ i => simp only [map_smul,smul_eq_mul]; exact a.mul i

theorem RotPol.sum {ι : Type*} (s : Finset ι) {f : ι → G → U} (h : ∀ i, RotPol (f i)) :
    RotPol (fun g => ∑ i ∈ s, f i g) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact .const _
  | @insert i s hi ih => simp only [Finset.sum_insert hi]; exact (h i).add ih

theorem RotPol.mul {A : Type*} [Ring A] [Algebra ℂ A] {f h : G → A}
    (a : RotPol f) (b : RotPol h) : RotPol (fun g => f g * h g) := by
  induction a with
  | const v => exact b.linear (LinearMap.mulLeft ℂ v)
  | add _ _ i j => simp only [add_mul]; exact i.add j
  | scale p _ i => simp only [smul_mul_assoc]; exact .scale p i

end FrameRotations

#print axioms FrameRotations.RotPol.linear
#print axioms FrameRotations.RotPol.scalar
#print axioms FrameRotations.RotPol.sum
#print axioms FrameRotations.RotPol.mul
