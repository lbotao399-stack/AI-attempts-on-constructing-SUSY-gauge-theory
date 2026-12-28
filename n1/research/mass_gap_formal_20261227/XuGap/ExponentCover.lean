import Mathlib.Topology.Baire.Lemmas
import Mathlib.Analysis.LocallyConvex.Bounded
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# A countable closed cover for spectator-dependent positive powers
-/
noncomputable section
open Filter Topology Set TopologicalSpace
open scoped Pointwise
namespace XuGap

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E]
    (L : ℝ → E →L[ℂ] ℂ)

def TestPowers :=
  ∀ x, ∃ C δ : ℝ, 0 < δ ∧ ∀ᶠ t : ℝ in atTop, ‖L t x‖ ≤ C * Real.exp (-δ*t)

def powerSet (n : ℕ) : Set E :=
  {x | ∀ t : ℝ, (n:ℝ) ≤ t → ‖L t x‖ ≤ (n:ℝ) * Real.exp (-((n:ℝ)+1)⁻¹*t)}

theorem powerSet_closed (n : ℕ) : IsClosed (powerSet L n) := by
  unfold powerSet
  simp only [Set.setOf_forall]
  exact isClosed_iInter fun t => isClosed_iInter fun _ =>
    isClosed_le (L t).continuous.norm continuous_const

theorem powerSet_cover (h : TestPowers L) : (⋃ n, powerSet L n) = univ := by
  apply eq_univ_iff_forall.mpr
  intro x
  obtain ⟨C,δ,hδ,hb⟩ := h x
  obtain ⟨a,ha⟩ := eventually_atTop.mp hb
  obtain ⟨n,hn⟩ := exists_nat_ge (max (max a C) δ⁻¹)
  have hc := le_trans (le_max_right a C) ((le_max_left _ _).trans hn)
  have he : ((n:ℝ)+1)⁻¹ ≤ δ := by
    exact inv_le_of_inv_le₀ hδ (le_trans ((le_max_right _ _).trans hn) (by linarith))
  refine mem_iUnion.mpr ⟨n,fun t ht => ?_⟩
  refine (ha t (((le_max_left a C).trans (le_max_left _ _)).trans (hn.trans ht))).trans ?_
  exact (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_right (neg_le_neg he) ((Nat.cast_nonneg n).trans ht)))
        (Nat.cast_nonneg _))

#print axioms XuGap.powerSet_closed
#print axioms XuGap.powerSet_cover

end XuGap
