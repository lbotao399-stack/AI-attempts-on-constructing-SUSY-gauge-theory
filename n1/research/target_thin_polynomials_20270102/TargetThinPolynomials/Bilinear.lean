import TargetThinPolynomials.Faces

/-! The two chiral bilinears each cost three pairs with coefficients of modulus two and one constant of modulus six. -/

namespace TargetThinPolynomials
noncomputable section
open Paper Matrix MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+} {β : ℝ} {c : SU2 → ℝ}

open TargetThinGluino
open TargetThinNull
open TargetThinAnnihilator
variable {A A' : Observable N} {q q' : ℕ} {B B' : ℝ}
open TargetReconstruction BareReading
open TargetBareClover
theorem one_letter (i : Component N) :
    costs 1 1 (fun _ => gluino i) := by
  have h := costs.atom [i] (fun _ => (1:ℂ)) (B := 1) (by simp)
  have e : word [i] = gluino i := by
    simp [word]
    rfl
  simp only [one_smul, e, List.length_singleton] at h
  exact h

theorem wedge_price (x : Lattice N) (b : Bool) (a : Fin 3) :
    costs 2 1 (fun _ => seenGluinos x (wedge b a)) := by
  have h (i j : Fin 4) : costs 2 1
      (fun _ => gluino (x,i,a) * gluino (x,j,a)) := by
    have h := (one_letter (N := N) (x,i,a)).mul (one_letter (x,j,a))
    rw [one_mul] at h
    exact h
  cases b <;> simp only [wedge, psi, ↓reduceIte, Bool.false_eq_true, map_mul, center_psi] <;>
    exact h _ _

theorem bilinear_price (x : Lattice N) (b : Bool) :
    costs 2 12 (fun U => latticeField x U (.bilinear b)) := by
  let V : Fin 3 → Observable N := fun a _ => seenGluinos x (wedge b a)
  have hv := costs.sum Finset.univ V (fun _ => 1) (fun a _ => wedge_price x b a)
  let z : ℂ := if b then 2 else -2
  have hn : ‖z‖ = 2 := by cases b <;> simp [z]
  have hk := (hv.scale z).add ((costs.one (N := N)).scale (-6))
  rw [hn] at hk
  have h12 : (2:ℝ) * (∑ _ : Fin 3, (1:ℝ)) + ‖(-6:ℂ)‖ * 1 = 12 := by norm_num
  rw [h12] at hk
  have he : z • (∑ i, V i) + (-6:ℂ) • (1 : Observable N) =
      (fun U => latticeField x U (.bilinear b)) := by
    funext U
    rw [← exact_bilinear, site_evaluation, read_bilinear]
    rw [map_sub, map_smul, map_sum, map_nsmul, map_one, Pi.add_apply, Pi.smul_apply,
      Finset.sum_apply, Pi.smul_apply, Pi.one_apply, neg_smul, sub_eq_add_neg]
    congr 1
  rw [he] at hk
  exact hk

end
end TargetThinPolynomials

#print axioms TargetThinPolynomials.one_letter
#print axioms TargetThinPolynomials.wedge_price
#print axioms TargetThinPolynomials.bilinear_price
