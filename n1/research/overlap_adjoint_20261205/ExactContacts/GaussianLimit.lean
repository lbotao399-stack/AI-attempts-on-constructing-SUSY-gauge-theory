import ExactContacts.MarkedPair
import XuGap.ActualU1SourceWellDefinedU01

/-! # Passing to the singular matrix without dividing by its Pfaffian -/

noncomputable section
open scoped Matrix ComplexConjugate
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open scoped ComplexOrder
open XuGap.ActualU1SourceWellDefinedU01

theorem continuous_gaussian (w : Bra (Slot n)) :
    Continuous fun M : Op n => gaussian M w := by
  have h : w ∈ Submodule.span ℂ
      (Set.range fun x : (k : ℕ) × (Fin k → Test (Slot n)) => blade x.2) := by
    unfold blade
    rw [ExteriorAlgebra.ιMulti_span]
    exact Submodule.mem_top
  induction h using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨⟨k,f⟩,rfl⟩ := hw
    simp only [gaussian_blade]
    exact orderedWord_continuous _ _ _ _ (by unfold orderedMatrix; fun_prop) continuous_const
  | zero => simp only [map_zero]; exact continuous_const
  | add _ _ _ _ a b => simpa only [map_add] using a.add b
  | smul c _ _ a => simpa only [map_smul] using a.const_smul c

theorem continuous_mass (D : Op n) (w : Bra (Slot n)) :
    Continuous fun m : ℝ => gaussian (charge * deformed D m) w := by
  exact (continuous_gaussian w).comp (show Continuous fun m : ℝ =>
    charge * deformed D m from by unfold deformed; fun_prop)

theorem positive_limit (D : Op n)
    (inv : ∀ m : ℝ, 0 < m → m ≤ 1 → ∃ F : Op n, Resolvent D F m)
    (a : ∀ m : ℝ, 0 < m → m ≤ 1 → 0 ≤ gaussian (charge * deformed D m) 1)
    {p q : Point n} (d : p ≠ q) :
    0 ≤ gaussian (charge * D) (mark p * mark q) := by
  let f := fun m : ℝ => gaussian (charge * deformed D m) (mark p * mark q)
  have g : Set.Ioc (0 : ℝ) 1 ⊆ {m | 0 ≤ f m} := fun m t => by
    obtain ⟨F,e⟩ := inv m t.1 t.2
    exact positive_pair e t.1.le t.2 (a m t.1 t.2) d
  have t : (0 : ℝ) ∈ closure (Set.Ioc (0 : ℝ) 1) := by rw [closure_Ioc zero_ne_one]; simp
  have c : Continuous f := continuous_mass _ _
  have h : 0 ≤ f 0 := closure_minimal g (isClosed_le continuous_const c) t
  simpa [f,deformed] using h

end ExactContacts.Marked
