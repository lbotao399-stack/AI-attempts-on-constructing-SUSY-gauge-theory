import KernelJets.Determinant

/-! Currying the determinant of the relative matrix at the identity spends the sum of the row rates. The undifferentiated row product has cost one. -/
namespace XuGap.KernelJets
noncomputable section
open scoped BigOperators

open WickJets Matrix
open scoped ContDiff
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {K : ℕ} {u : E} {D B : ℝ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def determinant : MultilinearMap ℝ (fun _ : ι => PiLp 1 (fun _ : ι => ℝ)) ℝ :=
  (Matrix.detRowAlternating (n := ι) (R := ℝ)).toMultilinearMap.compLinearMap
    (fun _ => (WithLp.linearEquiv 1 ℝ (ι → ℝ)).toLinearMap)

theorem det_bound (f : ι → PiLp 1 (fun _ : ι => ℝ)) :
    ‖determinant f‖ ≤ 1 * ∏ i, ‖f i‖ := by
  simp only [one_mul,one_norm]
  exact determinant_le (Matrix.of (fun i j => f i j))

theorem at_identity (hd : 0 ≤ D) (A : E → Matrix ι ι ℝ)
    (h : ∀ i, priced K u D 1 (fun z => WithLp.toLp 1 (A z i))) :
    priced K u (Fintype.card ι * D) 1 (fun z => (A z).det) := by
  let e := Fintype.equivFin ι
  let T := MultilinearMap.domDomCongr e (determinant (ι := ι))
  have norm (m : Fin (Fintype.card ι) → PiLp 1 (fun _ : ι => ℝ)) :
      ‖T m‖ ≤ 1 * ∏ i, ‖m i‖ := by
    have v := det_bound (fun i => m (e i))
    rwa [Equiv.prod_comp e (fun i => ‖m i‖)] at v
  let L := T.mkContinuous 1 norm
  have c : ‖L‖ ≤ 1 := T.mkContinuous_norm_le zero_le_one norm
  have hc := inserted L (fun i z => WithLp.toLp 1 (A z (e.symm i)))
    (fun _ => D) (fun _ => 1) (fun i => h (e.symm i))
  have eq : (fun w => L (fun i => WithLp.toLp 1 (A w (e.symm i)))) = fun w => (A w).det := by
    funext w
    change determinant (fun i => WithLp.toLp 1 (A w (e.symm (e i)))) = _
    simp only [e.symm_apply_apply]
    rfl
  rw [eq] at hc
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    Finset.prod_const_one,mul_one] at hc
  exact ⟨hc.1,fun k hk => (hc.2 k hk).trans (by
    rw [mul_one]
    exact mul_le_of_le_one_right (by positivity) c)⟩

end
end XuGap.KernelJets
#print axioms XuGap.KernelJets.determinant
#print axioms XuGap.KernelJets.det_bound
#print axioms XuGap.KernelJets.at_identity
