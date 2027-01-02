import Paper.Ordered

/-! # All odd orders in the two chiral bilinears -/

namespace Paper.Axial
open MeasureTheory Occupied Matrix
open scoped Matrix.Norms.L2Operator SchwartzMap
noncomputable section
variable {k : ℕ}

lemma bilinear_sum (m : Fin k → Field) (a : ∀ j, ¬ (m j).fermionic) :
    ∃ r : ℤ, ∑ j, fieldChirality (m j) = 2*(k:ℤ) + 4*r := by
  induction k with
  | zero => exact ⟨0,by simp⟩
  | succ k ih =>
    obtain ⟨r,h⟩ := ih (fun j => m j.succ) (fun j => a _)
    have t := a 0
    rw [Fin.sum_univ_succ,h]
    cases e : m 0 with
    | bilinear u =>
      cases u
      · refine ⟨r-1,?_⟩
        simp only [fieldChirality,Bool.false_eq_true,if_false]
        push_cast
        ring
      · refine ⟨r,?_⟩
        simp only [fieldChirality,if_true]
        push_cast
        ring
    | strength _ _ _ => simp [e,Field.fermionic] at t

/-- Any linear combinations of the two bilinears are allowed. -/
theorem odd_forbidden (Z : Matrix Field Field ℂ)
    (p : ∀ l m : Field, ¬ (l.fermionic ↔ m.fermionic) → Z l m = 0)
    (l : Fin k → Field) (a : ∀ j, ¬ (l j).fermionic) (o : Odd k)
    (m : Fin k → Field) (s : ∀ j, Z (l j) (m j) ≠ 0) :
    ¬ (4:ℤ) ∣ ∑ j, fieldChirality (m j) := by
  have b (j) : ¬ (m j).fermionic := fun h => s j (p _ _ fun e => a j (e.mpr h))
  obtain ⟨r,h⟩ := bilinear_sum m b
  obtain ⟨i,e⟩ := o
  rintro ⟨d,f⟩
  omega

theorem odd_bilinears :
    ∃ B₀ : ℕ, ∀ B : ℕ+, B₀ ≤ B → ∃ ε > (0:ℝ), ∃ c : SU2 → ℝ, IsCutoff c ∧
      ∀ (M : ℕ+) (a β : ℝ) (Z : Matrix Field Field ℂ),
      (∀ l m : Field, ¬ (l.fermionic ↔ m.fermionic) → Z l m = 0) →
      ∀ (k : ℕ), Odd k → ∀ l : Fin k → Field, (∀ j, ¬ (l j).fermionic) →
      ∀ f : 𝓢(Fin k → Space, ℂ), TimeOrdered f →
      let N := M*2*B
      latticeCorrelation (N:=N) a β c Z l f = 0 ∧
      ∀ t : ℝ, t ≤ ε → ∀ F : GaugeField (N*2) → ℝ,
        let w := (hardSet (N*2) t).indicator (fun U => Real.exp (-F U))
        (∫ U, (w U : ℂ) * berezin (gaussian (onSpin (N:=N) chargeConj * overlap (opposite N) (fermionLinks U)) *
          smearedFields N a Z l f U) ∂gaugeMeasure (N*2)) = 0 := by
  obtain ⟨B₀,H⟩ := both_cutoffs
  refine ⟨B₀,fun B b => ?_⟩
  obtain ⟨ε,e,c,h,r⟩ := H B b
  exact ⟨ε,e,c,h,fun M a β Z p k o l g f s => r M a β Z k l f s (odd_forbidden Z p l g o)⟩

end
end Paper.Axial
