import Su2Block.Operators

/-! Finite exterior decompositions, including the empty wedge. The row size is kept separate so that physical rows and weighted odd tags can share the algebra. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace XuGap.Su2Construction.Joint
open XuGap.Su2Construction.Block
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 1100000
set_option maxRecDepth 4400

variable {n l : ℕ}

variable {I : Type}

structure Size (I : Type) where
  cost : Test I → ℝ
  nonneg : ∀ u, 0 ≤ cost u
  control : ∃ K : ℝ, 1 ≤ K ∧ ∀ u i, ‖u i‖ ≤ K * cost u

inductive Decomposition (s : Size I) : Bra I → ℝ → Prop where
  | zero : Decomposition s 0 0
  | wedge {k : ℕ} (f : Fin k → Test I) : Decomposition s (blade f) (∏ i, s.cost (f i))
  | add {p q : Bra I} {x y : ℝ} : Decomposition s p x → Decomposition s q y →
      Decomposition s (p+q) (x+y)
  | scale {p : Bra I} {x : ℝ} (z : ℂ) : Decomposition s p x → Decomposition s (z • p) (‖z‖*x)

variable {s : Size I} {p q : Bra I} {x y : ℝ}

theorem Decomposition.nonneg (h : Decomposition s p x) : 0 ≤ x := by
  induction h with
  | zero => exact le_rfl
  | wedge f => exact Finset.prod_nonneg fun i _ => s.nonneg _
  | add _ _ a b => exact add_nonneg a b
  | scale z _ a => exact mul_nonneg (norm_nonneg _) a

theorem decomposable (s : Size I) (p : Bra I) : ∃ x, Decomposition s p x := by
  apply blade_span p (fun q => ∃ x, Decomposition s q x)
  · exact fun _ f => ⟨_,.wedge f⟩
  · rintro z q ⟨x,h⟩
    exact ⟨_,h.scale z⟩
  rintro a b ⟨_,ha⟩ ⟨_,hb⟩
  exact ⟨_,ha.add hb⟩

theorem Decomposition.concat {k l : ℕ} (f : Fin k → Test I) (g : Fin l → Test I) :
    Decomposition s (blade f * blade g) ((∏ i, s.cost (f i)) * ∏ i, s.cost (g i)) := by
  have h := Decomposition.wedge (s:=s) (Fin.append f g)
  rw [Su2Construction.blade_append,Fin.prod_univ_add] at h
  simpa only [Fin.append_left,Fin.append_right] using h

theorem Decomposition.mul (h : Decomposition s p x) (g : Decomposition s q y) :
    Decomposition s (p*q) (x*y) := by
  induction h with
  | zero => rw [zero_mul,zero_mul]; exact .zero
  | add _ _ a b => rw [add_mul,add_mul]; exact a.add b
  | scale z _ a => rw [smul_mul_assoc,mul_assoc]; exact a.scale z
  | wedge f =>
    induction g with
    | zero => rw [mul_zero,mul_zero]; exact .zero
    | add _ _ a b => rw [mul_add,mul_add]; exact a.add b
    | scale z _ a => rw [mul_smul_comm,mul_left_comm]; exact a.scale z
    | wedge g => exact .concat f g

def exterior (s : Size I) (p : Bra I) := sInf {x | Decomposition s p x}

theorem nonnegative (s : Size I) (p : Bra I) : 0 ≤ exterior s p :=
  Real.sInf_nonneg fun _ h => Decomposition.nonneg h

theorem Decomposition.bound (h : Decomposition s p x) : exterior s p ≤ x :=
  csInf_le ⟨0,fun _ g => Decomposition.nonneg g⟩ h

theorem le_cost (s : Size I) (p : Bra I) {v : ℝ}
    (h : ∀ x, Decomposition s p x → v ≤ x) : v ≤ exterior s p :=
  le_csInf (decomposable _ _) fun x => h x

theorem le_multiple (s : Size I) (p : Bra I) {v K : ℝ} (hk : 0 ≤ K)
    (h : ∀ x, Decomposition s p x → v ≤ K*x) : v ≤ K*exterior s p := by
  rcases hk.eq_or_lt with he | hp
  · obtain ⟨_,g⟩ := decomposable s p
    simpa only [← he,zero_mul] using h _ g
  rw [← div_le_iff₀' hp]
  exact le_cost _ _ fun x hx => (div_le_iff₀' hp).mpr (h _ hx)

end XuGap.Su2Construction.Joint
end
