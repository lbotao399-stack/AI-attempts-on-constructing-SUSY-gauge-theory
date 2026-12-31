import WickJets.Variation

/-! Charge a moving path row by its norm on the all-positive envelope. Keep the short class match, specified destination, receiver class and incompatible zeros. -/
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

theorem idle (K : ℕ) (x : E) (D : ℝ) : priced K x D ‖(0:ℂ)‖ (fun _ => (0:ℂ)) := by
  refine ⟨contDiff_const,fun m _ => ?_⟩
  by_cases e : m = 0
  · simp [e]
  · simp [iteratedFDeriv_const_of_ne e]

theorem single {A : Entry Ω α} (V : Variation A K u D) (p : A.Path) :
    priced K a D ‖(test A (fun _ : Unit => 1) (by simp)).value () p‖
      (fun w => (V.atField w).value z p) := by
  change priced K a D ‖(1:ℂ) * A.bound p‖ (V.value z p)
  rw [one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (A.nn p)]
  exact V.bound z p a

include ha in
theorem open_price [DecidableEq Y] (y : Y) (t : label A C k i) :
    priced K a D ‖openRead (mass A) (mass C) k () i y t‖
      (fun w => openRead (varying A V w) (varying C P w) k z i y t) := by
  rcases t with t|(⟨j,p⟩|q)
  · exact (V i y).layer_price ha z a t.val
  · by_cases he : y = j
    · subst j
      simp only [openRead,Sum.elim,if_true]
      exact single z a (V i y) p.val
    · simp only [openRead,Sum.elim,if_neg he]
      exact idle K a D
  · exact idle K a D

include ha in
theorem pair_price (t : label A C k i) (r : label A C k j) :
    priced K a D ‖pairRead (mass A) (mass C) k () i j t r‖
      (fun w => pairRead (varying A V w) (varying C P w) k z i j t r) := by
  rcases t with t|(w|⟨l,p⟩)
  · rcases r with r|r
    · by_cases e : r = t
      · subst r
        simp only [pairRead,Sum.elim,shortTag,if_true]
        exact (P i j).layer_price ha z a t.val
      · simp only [pairRead,Sum.elim,shortTag,Option.some.injEq,if_neg e]
        exact idle K a D
    · simp only [pairRead,Sum.elim,shortTag,reduceCtorEq,if_false]
      exact idle K a D
  · exact idle K a D
  · by_cases he : j = l
    · subst l
      rcases r with r|r
      · by_cases e : r = 0
        · subst r
          simp only [pairRead,Sum.elim,shortTag,and_self,if_true]
          exact single z a (P i j) p.val
        · simp only [pairRead,Sum.elim,shortTag,true_and,Option.some.injEq,if_neg e]
          exact idle K a D
      · simp only [pairRead,Sum.elim,shortTag,true_and,reduceCtorEq,if_false]
        exact idle K a D
    · simp only [pairRead,Sum.elim,he,false_and,if_false]
      exact idle K a D

end
end XuGap.WickJets
#print axioms XuGap.WickJets.idle
#print axioms XuGap.WickJets.single
#print axioms XuGap.WickJets.open_price
#print axioms XuGap.WickJets.pair_price
