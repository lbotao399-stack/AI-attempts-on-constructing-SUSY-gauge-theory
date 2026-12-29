import XuGap.ActualU03RadiusGrowth948

/-! The single delayed superlog remainder inequality of original
(122.2) supplies every radius and sum budget of the actual fit. -/
noncomputable section
namespace XuGap.ActualU03BudgetAssembly948
open scoped BigOperators
open XuGap.ActualU03RadiusBudget948 XuGap.ActualU03RadiusGrowth948

theorem radius_step_four (x y d:ℝ) (hx:0<x) (hxy:x≤y)
    (hZ:60≤Z x) (hd:0≤d) (h:400*d*(Z y)^32≤y-x) :
    4*d≤radius y-radius x := by
  have hY:60≤Z y:=hZ.trans (by unfold Z; gcongr)
  have hp:0<Z y:=by linarith
  have h1:4*d≤(y-x)/(2*(Z y)^30) := by
    apply (le_div_iff₀ (by positivity)).2
    have hpow: (Z y)^30≤(Z y)^32 := by
      gcongr <;> linarith
    have hc:4*d*(2*(Z y)^30)≤400*d*(Z y)^32:=by
      have e:=mul_le_mul_of_nonneg_left hpow (show 0≤d by exact hd)
      nlinarith only [e,mul_nonneg hd (pow_nonneg hp.le 32)]
    exact hc.trans h
  exact h1.trans (radius_growth x y hx hxy hZ)

theorem actual_budget (x ell:ℝ) (hx:0<x) (he:0<ell) (hZ:60≤Z x) (d:ℕ→ℝ)
    (hd:∀ j,0≤d j) (h:∀ j,400*d j*(Z (x+(j+1:ℕ)*ell))^32≤ell) :
    let r:=fun s:ℕ=>radius (x+s*ell)
    (∀ s,0<r s) ∧ (∀ i j,i≤j → r i≤r j) ∧
    (∀ s,∑ j∈Finset.range s,d j≤(r s-r 0)/4) ∧
    (∀ s,∑ j∈Finset.range s,d j/r (j+1)≤1/400) := by
  intro r
  have hpos(s:ℕ):0<x+(s:ℝ)*ell:=by positivity
  have hZs(s:ℕ):60≤Z (x+s*ell) := hZ.trans (by
    unfold Z
    exact add_le_add_left (Real.log_le_log hx (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) he.le))) _)
  have hr(s:ℕ):0<r s:=div_pos (hpos s) (pow_pos (by linarith [hZs s]) _)
  have hf(j:ℕ):4*d j≤r (j+1)-r j:=by
    apply radius_step_four _ _ _ (hpos _) (by push_cast; nlinarith) (hZs j) (hd j)
    have e:x+(j+1:ℕ)*ell-(x+j*ell)=ell:=by push_cast; ring
    rw [e]; exact h j
  have hm:Monotone r:=monotone_nat_of_le_succ (fun j=>by linarith [hf j,hd j])
  refine ⟨hr,fun i j hij=>hm hij,?_,?_⟩
  · intro s
    induction s with
    | zero=>simp
    | succ s ih=>rw [Finset.sum_range_succ]; linarith [hf s,ih]
  · intro s
    have e:=telescope_budget x ell hx he (by linarith) d hd h s
    have a:(Z x)⁻¹≤1:=by
      rw [inv_eq_one_div,div_le_iff₀ (by linarith : 0<Z x)]
      linarith
    exact e.trans (by linarith)

end XuGap.ActualU03BudgetAssembly948
end
#print axioms XuGap.ActualU03BudgetAssembly948.radius_step_four
#print axioms XuGap.ActualU03BudgetAssembly948.actual_budget
