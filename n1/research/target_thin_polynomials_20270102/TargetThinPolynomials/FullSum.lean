import TargetThinPolynomials.CostsOfSums

/-! Expand in order using the original normalized expectation at each step. The induction keeps the already chosen letters on the left. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
open TargetThinAnnihilator
variable {A A' : Observable N} {q q' : ℕ} {B B' : ℝ}
open TargetThinRows TargetThinVolume
variable {α ι : Type} [Fintype ι]
theorem full_sum (hc : IsCutoff c) (z : α → ι → ℂ)
    (F G : α × ι → Observable N) (hF : ∀ i, Tame (F i)) (hG : ∀ i, Tame (G i))
    (w : List α) {L L' : Observable N} (hL : Tame L) (hL' : Tame L')
    (h : ∀ l, liveList z w l →
      ‖expectation β c (L * (l.map F).prod) -
        expectation β c (L' * (l.map G).prod)‖ ≤ B) :
    ‖expectation β c (L * (w.map (loadSlot z F)).prod) -
      expectation β c (L' * (w.map (loadSlot z G)).prod)‖ ≤
      (w.map (totalWeight z)).prod * B := by
  induction w generalizing L L' with
  | nil => simpa only [List.map_nil,List.prod_nil,one_mul] using h [] ⟨rfl,fun _ hi => (List.not_mem_nil hi).elim⟩
  | cons a w ih =>
    have hf : Tame (w.map (loadSlot z F)).prod :=
      tame_product _ _ fun i _ => tame_combine _ (fun j => hF (i,j))
    have hg : Tame (w.map (loadSlot z G)).prod :=
      tame_product _ _ fun i _ => tame_combine _ (fun j => hG (i,j))
    simp only [List.map_cons,List.prod_cons,mul_assoc]
    refine compare_combine hc (z a) (F := fun j => F (a,j)) (G := fun j => G (a,j))
      (fun j => hF _) (fun j => hG _) hL hf hL' hg ?_
    intro i hi
    refine ih (hL.mul (hF (a,i))) (hL'.mul (hG (a,i))) ?_
    intro l hl
    have he : liveList z (a :: w) ((a,i) :: l) := by
      refine ⟨by simp only [List.map_cons,hl.1],?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hj'
      · exact hi
      exact hl.2 _ hj'
    simpa only [List.map_cons,List.prod_cons,mul_assoc] using h _ he

theorem combined_price (hc : IsCutoff c) (z : α → ι → ℂ)
    (F G : α × ι → Observable N) (hF : ∀ i, Tame (F i)) (hG : ∀ i, Tame (G i))
    (w : List α)
    (h : ∀ l, liveList z w l →
      ‖expectation β c (l.map F).prod -
        expectation β c (l.map G).prod‖ ≤ B) :
    ‖expectation β c (w.map (loadSlot z F)).prod -
      expectation β c (w.map (loadSlot z G)).prod‖ ≤ (w.map (totalWeight z)).prod * B := by
  simpa only [one_mul] using full_sum (β := β) hc z F G hF hG w (B := B)
    (L := 1) (L' := 1) (tame_const _) (tame_const _) (fun l hl => by
      simpa only [one_mul] using h l hl)

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.full_sum
#print axioms TargetThinPolynomials.combined_price
