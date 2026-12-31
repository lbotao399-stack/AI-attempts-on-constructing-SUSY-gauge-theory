import WickJets.Moving
import ConnectedGas.ListPrice

/-! Reduce duplicate physical keys at every parameter. An admissible list has the same key embedding and assignments at every parameter. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open SignedRows RetainedPaths GroupedPaths
variable {Ω X I Y : Type} {N n k : ℕ} {α s q h : ℝ}
open scoped ContDiff
variable [MeasurableSpace Ω] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : E} {K : ℕ} {D : ℝ}
variable (A : Paths Ω α (Fin N) Y) (C : Paths Ω α (Fin N) (Fin N)) (k : ℕ)
    (V : family A K u D) (P : family C K u D)
    (ha : 0 ≤ α) (i j : Fin N) (z : Ω) (a : E)

open ConnectedGas ActualExteriorCoefficientRead851 PhysicalKeys
variable [Fintype Y] [LinearOrder Y] (hd : 0 ≤ D)
    (hh : 0 < h) (hs : 0 ≤ s) (op : A.cap s) (sq : squareRows C.price q)
    {m b : ℕ} [NeZero m] {U : Ω → ActualFiniteSU2OverlapU01.Config m}
    {X₀ : Fin N → ActualFiniteSU2OverlapU01.Site m}
    {Y₀ : Y → ActualFiniteSU2OverlapU01.Site m}
    (G : letter A C k → chains m) (g : assigned A C k U X₀ Y₀ b G)

include hh in
theorem reduced_word {r : ℕ} (key : Fin r ↪ Fin N) (τ : assignment A C k key)
    (ok : admissible A C k (word A C k key τ)) (y : Finset Y) :
    actualOutputCoefficient y
      (reduced (varying A V a) (varying C P a) k h z (word A C k key τ)) =
      reading (varying A V a) (varying C P a) k key h τ z y := by
  have h₀ : admissible (varying A V a) (varying C P a) k (word A C k key τ) := ok
  rw [reduced,if_pos h₀]
  exact state_read (varying A V a) (varying C P a) k key hh τ z y

theorem rejected (l : List (letter A C k)) (bad : ¬admissible A C k l) (h : ℝ) (y : Finset Y) :
    actualOutputCoefficient y (reduced (varying A V a) (varying C P a) k h z l) = 0 := by
  have h₀ : ¬admissible (varying A V a) (varying C P a) k l := bad
  rw [reduced,if_neg h₀,map_zero]

include ha hd hh hs op sq g in
theorem list_price (l : List (letter A C k)) :
    ∃ B : Finset Y → ℝ, (∀ y, 0 ≤ B y) ∧
      (∑ y, B y) * chainsCost A C k G l ≤ bill A C k s q h l ∧
      ∀ y z a, priced K a (l.length*D) (B y)
        (fun w => actualOutputCoefficient y (reduced (varying A V w) (varying C P w) k h z l)) := by
  by_cases ok : admissible A C k l
  · obtain ⟨e,τ,eq⟩ := list_keys A C k l ok
    obtain ⟨B,nn,bd,de⟩ := moving A C k V P ha e τ hd hh hs op sq
    refine ⟨B,nn,?_,?_⟩
    · rw [eq,chains_word,billed]
      exact (mul_le_mul_of_nonneg_left (reserve_le A C k e g τ) (Finset.sum_nonneg fun i _ => nn i)).trans
        ((le_div_iff₀ (zero_lt_one.trans_le (fees_ge A C k e ha zero_le_one τ))).mp bd)
    · intro y z a
      have same (w : E) : actualOutputCoefficient y (reduced (varying A V w) (varying C P w) k h z l) =
          reading (varying A V w) (varying C P w) k e h τ z y := by
        have ok' : admissible A C k (word A C k e τ) := eq ▸ ok
        exact (congrArg (fun l => actualOutputCoefficient y (reduced (varying A V w) (varying C P w)
          k h z l)) eq).trans (reduced_word A C k V P z w hh e τ ok' y)
      simp only [same]
      exact de y z a
  · refine ⟨fun _ => 0,fun _ => le_rfl,?_,?_⟩
    · simpa using bill_nn A C k hs hh.le q l
    · intro y z a
      simp only [rejected A C k V P z _ l ok]
      simpa only [norm_zero] using idle K a (l.length*D)

end
end XuGap.WickJets
#print axioms XuGap.WickJets.reduced_word
#print axioms XuGap.WickJets.rejected
#print axioms XuGap.WickJets.list_price
