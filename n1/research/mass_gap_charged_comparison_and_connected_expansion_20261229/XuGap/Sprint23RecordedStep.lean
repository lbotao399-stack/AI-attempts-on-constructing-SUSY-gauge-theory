import XuGap.Sprint23ConnStep
import Mathlib.Tactic.DeriveFintype

/-! Concrete coefficient space retaining selected sites and cover witnesses.
The weight counts the union of the recorded balls, not the number of nonzero
slots. Different records remain separate until the absolute sum. -/
noncomputable section
namespace XuGap.Sprint23
open Finset Records
open scoped Records

structure Stamp (V W : Type*) where
  sites : Finset V
  balls : Finset W
  deriving Fintype

variable {V W I J O R : Type*} [DecidableEq V] [DecidableEq W]

instance stampMonoid : CommMonoid (Stamp V W) where
  one := ⟨∅,∅⟩
  mul g h := ⟨g.sites ∪ h.sites, g.balls ∪ h.balls⟩
  one_mul := by
    rintro ⟨s,b⟩
    change Stamp.mk (∅ ∪ s) (∅ ∪ b) = Stamp.mk s b
    simp
  mul_one := by
    rintro ⟨s,b⟩
    change Stamp.mk (s ∪ ∅) (b ∪ ∅) = Stamp.mk s b
    simp
  mul_assoc := by
    rintro ⟨s,b⟩ ⟨t,c⟩ ⟨z,d⟩
    change Stamp.mk (s ∪ t ∪ z) (b ∪ c ∪ d) = Stamp.mk (s ∪ (t ∪ z)) (b ∪ (c ∪ d))
    rw [union_assoc,union_assoc]
  mul_comm := by
    rintro ⟨s,b⟩ ⟨t,c⟩
    change Stamp.mk (s ∪ t) (b ∪ c) = Stamp.mk (t ∪ s) (c ∪ b)
    rw [union_comm s,union_comm b]

instance stampCost : Cost (Stamp V W) where
  wt g := Real.exp (2*(g.balls.card:ℝ))
  pos _ := Real.exp_pos _
  one := by change Real.exp (2*((∅ : Finset W).card:ℝ)) = 1; simp
  mul g h := by
    change Real.exp (2*(((g.balls ∪ h.balls).card):ℝ)) ≤ _
    rw [← Real.exp_add,Real.exp_le_exp]
    have hc : ((g.balls ∪ h.balls).card:ℝ) ≤ (g.balls.card:ℝ) + h.balls.card := by
      exact_mod_cast card_union_le g.balls h.balls
    linarith

variable [NormedCommRing R]

theorem join_stamps (g h : Stamp V W) (p q : R) :
    MonoidAlgebra.single g p * MonoidAlgebra.single h q =
      MonoidAlgebra.single (Stamp.mk (g.sites ∪ h.sites) (g.balls ∪ h.balls)) (p*q) :=
  MonoidAlgebra.single_mul_single

variable [Fintype V] [Fintype W]
theorem stamp_norm (g : Stamp V W) (p : R) :
    ‖MonoidAlgebra.single g p‖ = Real.exp (2*(g.balls.card:ℝ)) * ‖p‖ :=
  mass_single g p

variable [NormedAlgebra ℝ R] [NormOneClass R] [FiniteDimensional ℝ R] [DecidableEq O]
variable {X : I → Finset V} {A : Finset I} {o : I → O} {n : I → ℕ} {u v C : ℝ}

/-- A concrete instance of the regular two-mark bound, with actual
multiplication of the recorded support data and weighted absolute output. -/
theorem recorded_step (hu : 0 < u) (hu' : u ≤ 1) (hv : 4*u*v ≤ 1)
    (hC : 0 ≤ C) (hc : Cover A X o n v C)
    (a q : I → MonoidAlgebra R (Stamp V W)) {g₀ g₂ : ℝ} (h₀ : 0 ≤ g₀) (h₂ : 0 ≤ g₂)
    (ha : rooted A o n a g₀) (hq : rooted A o n q g₂) (hs : 300*C*g₀ ≤ u/16)
    (B : Finset J) (p : J → MonoidAlgebra R (Stamp V W)) (Y : J → Finset V) (l : J → ℕ)
    (hy : ∀ j ∈ B, ((Y j).card:ℝ) ≤ v*l j)
    (r : V → ℝ) (s : ℝ)
    (hdiam : ∀ i ∈ A, ∀ x ∈ X i, ∀ y ∈ X i, r x - r y ≤ (n i:ℝ)/2)
    (hr : ∀ i ∈ A, q i ≠ 0 → ∀ x ∈ X i, r x ≤ (n i:ℝ)/2)
    (hl : ∀ j ∈ B, ∀ x ∈ Y j, s - (l j:ℝ)/2 ≤ r x) :
    IsUnit (gas X a A) ∧
    (∑ j ∈ B, ∑ g : Stamp V W, Real.exp (2*(g.balls.card:ℝ)) *
      ‖(p j * covariance X a q A (Y j)) g‖) ≤
      (4800*C/u) * Real.exp (-s) * g₂ * ∑ j ∈ B, ‖p j‖ * Real.exp (l j:ℝ) :=
  conn_regular hu hu' hv hC hc a q h₀ h₂ ha hq hs B p Y l hy r s hdiam hr hl

end XuGap.Sprint23
#print axioms XuGap.Sprint23.Stamp
#print axioms XuGap.Sprint23.stampMonoid
#print axioms XuGap.Sprint23.stampCost
#print axioms XuGap.Sprint23.join_stamps
#print axioms XuGap.Sprint23.stamp_norm
#print axioms XuGap.Sprint23.recorded_step
