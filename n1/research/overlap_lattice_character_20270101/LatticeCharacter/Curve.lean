import WardLib.Sl2Weight

/-! Polynomial curves in arbitrary complex modules. No topology on the space of labels is needed. -/

noncomputable section

open Filter Topology Set Function
open GoT.WardLib
namespace LatticeCharacter

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

inductive Curve : (ℂ → V) → Prop where
  | fixed (v : V) : Curve (fun _ => v)
  | add {f g} : Curve f → Curve g → Curve (fun z => f z + g z)
  | scale {f} : Curve f → Curve (fun z => z • f z)

variable {W : Type*} [AddCommGroup W] [Module ℂ W]

theorem Curve.apply {f : ℂ → V} (hf : Curve f) (A : ℂ → V →ₗ[ℂ] W)
    (h : ∀ v, Curve (fun z => A z v)) : Curve (fun z => A z (f z)) := by
  induction hf with
  | fixed v => exact h v
  | add _ _ a b => simp only [map_add]; exact a.add b
  | scale _ a => simp only [map_smul]; exact a.scale

theorem Curve.linear {f : ℂ → V} (hf : Curve f) (A : V →ₗ[ℂ] W) :
    Curve (fun z => A (f z)) :=
  hf.apply (fun _ => A) (fun v => .fixed (A v))

theorem Curve.action {a : ℂ → V →ₗ[ℂ] W} {v : ℂ → V} (ha : Curve a) (hv : Curve v) :
    Curve (fun z => a z (v z)) := by
  refine hv.apply a fun w => ?_
  exact ha.linear (LinearMap.applyₗ (R := ℂ) w)

theorem Curve.monomial (n : ℕ) (x : V) : Curve (fun z : ℂ => z^n • x) := by
  induction n with
  | zero => simp only [pow_zero,one_smul]; exact .fixed _
  | succ n h => simp only [pow_succ',mul_smul]; exact h.scale

theorem Curve.expansion (s : Finset ℕ) (X : ℕ → V) :
    Curve (fun z : ℂ => ∑ k ∈ s, z^k • X k) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .fixed _
  | @insert k s hk ih => simp only [Finset.sum_insert hk]; exact (monomial _ _).add ih

end LatticeCharacter

#print axioms LatticeCharacter.Curve.apply
#print axioms LatticeCharacter.Curve.linear
#print axioms LatticeCharacter.Curve.action
#print axioms LatticeCharacter.Curve.monomial
#print axioms LatticeCharacter.Curve.expansion
