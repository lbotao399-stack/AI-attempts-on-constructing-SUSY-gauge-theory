import XuGap.FilledBoxes
import XuGap.FilledWalk
import XuGap.FilledGenerate

/-!
# Source data before any all-group price estimate

A separate estimate on one original set is enough. Its dimension
can depend on the set and need not be the largest permitted one.
-/

noncomputable section
open Real
namespace XuGap.Filled

variable {Λ ι : Type} [DecidableEq Λ]

structure Geometry (S : Scale) (G : ℝ) where
  K : ℕ
  g : ℕ
  p : ℕ
  Δ : ℝ
  hp : (p:ℝ) ≤ S.p
  hG : boxBudget K g p ≤ G
  hκ : S.κ = max (Δ-4) 0 + 4*S.δ

variable {S : Scale} {G C : ℝ} (Z : Geometry S G)

def oneSet (l : ℕ) (C : ℝ) (s : Finset ι) (x : ι → Entry Λ) : Prop :=
  (∀ i ∈ s, (x i).labels.Nonempty) ∧
  (∀ n, Nonempty (↥(choices s x n) ↪ BoxCode Z.K Z.g Z.p n)) ∧
  ∀ n, ∀ I ∈ choices s x n, ∃ w : ℝ, w ≤ Z.Δ * I.card - 4 * ((I.card:ℝ) - 1) ∧
    ∑ i ∈ onShell s x n with (x i).labels = I, price 1 3 (x i)
      ≤ C * exp ((w - 4 + (2*I.card - 1)*S.δ) * S.d l)

theorem oneSet.chart {l : ℕ} {s : Finset ι} {x : ι → Entry Λ}
    (h : oneSet Z l C s x) (hC : 0 ≤ C) :
    Singles s x G C (S.H l) (S.a l) := by
  refine ⟨h.1, ?_, ?_⟩
  · intro n
    obtain ⟨e⟩ := h.2.1 n
    exact (box_count _ e).trans (mul_le_mul_of_nonneg_right Z.hG (by positivity))
  · intro n I hI
    obtain ⟨w,hw,hx⟩ := h.2.2 n I hI
    unfold Scale.H Scale.a
    rw [Z.hκ]
    exact hx.trans <| mul_le_mul_of_nonneg_left (exp_le_exp.mpr <|
      dimension (S.nonneg _) S.hd (Nat.cast_nonneg _) hw) hC

omit [DecidableEq Λ] in
theorem Geometry.degree {I : Finset Λ} {m : ℕ} (e : ↥I ↪ Fin m × Fin Z.p) :
    (I.card:ℝ) ≤ S.p * m := by
  have h := Fintype.card_le_of_injective e e.injective
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] at h
  rw [mul_comm]
  exact le_trans (by exact_mod_cast h : (I.card:ℝ) ≤ (m:ℝ) * Z.p)
    (mul_le_mul_of_nonneg_left Z.hp (Nat.cast_nonneg m))

#print axioms XuGap.Filled.Geometry
#print axioms XuGap.Filled.oneSet
#print axioms XuGap.Filled.oneSet.chart
#print axioms XuGap.Filled.Geometry.degree

end XuGap.Filled
