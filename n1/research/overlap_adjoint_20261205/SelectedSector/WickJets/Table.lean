import WickJets.Record

/-! The scalar output of the full weighted Wick table is real multilinear in the complete rows, before the triangle inequality. Both powers of the inherited external weight stay in the formula. -/
namespace XuGap.WickJets
noncomputable section
open scoped BigOperators

open SignedRows ActualWickOrderedRecords851 ActualWickRecordCoverage851
  ActualWickLiteralPathExpansion851 ActualWickTablePolynomial851 ActualExteriorCoefficientRead851
variable {Y B : Type} [Fintype Y] [LinearOrder Y] {n : ℕ} (key : Fin n → B)
    (A : Fin n → Y → ℂ) (C : Fin n → Fin n → ℂ) (h : ℝ) (t : Finset Y)

def table : MultilinearMap ℝ (fun _ : Fin n => row Y B) ℂ where
  toFun r := (h:ℂ)^t.card *
    actualTableRead (fun _ => (Finset.univ : Finset Y).toList)
      (opened A r) (paired key C r) (List.finRange n) t / (h:ℂ)^n
  map_update_add' := by
    intro inst r i x y
    have instance_eq : inst = instDecidableEqFin n := Subsingleton.elim _ _
    subst inst
    have e := table_update key A C (fun _ => (Finset.univ : Finset Y).toList)
      (List.finRange n) (List.nodup_finRange n) r i (List.mem_finRange i) 1 1 x y t
    simp only [one_smul,Complex.ofReal_one,one_mul] at e
    rw [e,mul_add,add_div]
  map_update_smul' := by
    intro inst r i a x
    have instance_eq : inst = instDecidableEqFin n := Subsingleton.elim _ _
    subst inst
    have e := table_update key A C (fun _ => (Finset.univ : Finset Y).toList)
      (List.finRange n) (List.nodup_finRange n) r i (List.mem_finRange i) a 0 x 0 t
    simp only [zero_smul,add_zero,Complex.ofReal_zero,zero_mul] at e
    rw [e,Complex.real_smul]
    ring

end
end XuGap.WickJets
#print axioms XuGap.WickJets.table
