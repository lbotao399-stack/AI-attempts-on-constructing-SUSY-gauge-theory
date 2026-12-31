import PairedWords.TranslateFamily

/-! Normalized finite means of complex readings, including the norm bound independent of the size of the cell. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open scoped ComplexConjugate
variable {I J : Type} [Fintype I]

def cellMean (f : I → ℂ) := (∑ j, f j) / (Fintype.card I : ℂ)

theorem mean_congr {f g : I → ℂ} (h : ∀ j, f j = g j) :
    cellMean f = cellMean g := congrArg cellMean (funext h)

theorem mean_equiv (e : I ≃ I) (f : I → ℂ) :
    cellMean (fun j => f (e j)) = cellMean f := by
  rw [cellMean,cellMean,e.sum_comp]

theorem cell_const [Nonempty I] (z : ℂ) : cellMean (fun _ : I => z) = z := by
  have hc : (Fintype.card I : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [cellMean,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,div_eq_iff hc,mul_comm]

theorem mean_sub (f g : I → ℂ) :
    cellMean (fun j => f j - g j) = cellMean f - cellMean g := by
  simp only [cellMean,Finset.sum_sub_distrib,sub_div]

theorem mean_mul (a : ℂ) (f : I → ℂ) :
    cellMean (fun j => a * f j) = a * cellMean f := by
  rw [cellMean,cellMean,← Finset.mul_sum,mul_div_assoc]

theorem mean_right_mul (f : I → ℂ) (a : ℂ) :
    cellMean (fun j => f j * a) = cellMean f * a := by
  simp only [mul_comm _ a,mean_mul]

theorem mean_star (f : I → ℂ) :
    cellMean (fun j => conj (f j)) = conj (cellMean f) := by
  simp [cellMean]

theorem mean_sum (f : I → J → ℂ) (s : Finset J) :
    cellMean (fun i => ∑ j ∈ s, f i j) = ∑ j ∈ s, cellMean (fun i => f i j) := by
  rw [cellMean,Finset.sum_comm,Finset.sum_div]
  rfl

theorem mean_le [Nonempty I] {f : I → ℂ} {C : ℝ} (h : ∀ j, ‖f j‖ ≤ C) :
    ‖cellMean f‖ ≤ C := by
  have hpos : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [cellMean,norm_div,Complex.norm_natCast,div_le_iff₀ hpos,mul_comm C]
  apply (norm_sum_le _ _).trans
  simpa using (Finset.sum_le_sum (s := Finset.univ) fun j _ => h j)

#print axioms PairedWords.cellMean
#print axioms PairedWords.mean_congr
#print axioms PairedWords.mean_equiv
#print axioms PairedWords.cell_const
#print axioms PairedWords.mean_sub
#print axioms PairedWords.mean_mul
#print axioms PairedWords.mean_right_mul
#print axioms PairedWords.mean_star
#print axioms PairedWords.mean_sum
#print axioms PairedWords.mean_le

end PairedWords
end
