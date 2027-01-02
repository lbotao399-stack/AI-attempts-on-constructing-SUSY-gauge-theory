import RetainedPaths.Inhomogeneous

/-! Each output can be read at its own field. The short contraction rows retain the square-sum estimate before taking an absolute value. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
open ActualWickOrderedRecords851 ActualWickTablePolynomial851
variable {Ω Y : Type} {n : ℕ} [LinearOrder Y] [Fintype Y]
variable (a : Ω → Fin n → Y → ℂ) (c : Ω → Fin n → Fin n → ℂ)

theorem independent_outputs {p : Fin n → Y → ℝ} {s b : Fin n → ℝ}
    (hp : ∀ i y, 0 ≤ p i y) (ha : ∀ x i y, ‖a x i y‖ ≤ p i y)
    (hs : ∀ i, ∑ y, p i y ≤ s i) (hc : ∀ x i, ∑ j, ‖c x i j‖^2 ≤ (b i)^2)
    {h : ℝ} (hh : 0 ≤ h) (x : Finset Y → Ω) :
    (∑ y : Finset Y, h^y.card * ‖actualTableRead (fun _ => (Finset.univ : Finset Y).toList)
      (a (x y)) (c (x y)) (List.finRange n) y‖) ≤
    ∏ i, Real.sqrt (1+(b i)^2) * (1+h*s i) := by
  let z := ∏ i, Real.sqrt (1+(b i)^2)
  have zp : 0 ≤ z := Finset.prod_nonneg (fun _ _ => Real.sqrt_nonneg _)
  have bound (y : Finset Y) :
      ‖actualTableRead (fun _ => (Finset.univ : Finset Y).toList)
        (a (x y)) (c (x y)) (List.finRange n) y‖ ≤
        z * ∑ u : Finset (Fin n), openPrice p (u.sort (· ≤ ·)) y := by
    refine (transfer_single (ha (x y))
      (actualWickState (signedBasis (Fin n)) (signedContraction (Fin n) (c (x y))) (List.finRange n))
      y).trans ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u _
    have t := coordinate _ b (hc (x y)) (List.finRange n) u
    rw [List.finRange, List.map_ofFn, List.prod_ofFn] at t
    exact mul_le_mul_of_nonneg_right t (openPrice_nn hp _ _)
  refine (Finset.sum_le_sum fun y _ =>
    mul_le_mul_of_nonneg_left (bound y) (pow_nonneg hh _)).trans ?_
  simp only [mul_left_comm _ z, ← Finset.mul_sum]
  rw [Finset.prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ zp
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm, Finset.prod_one_add, Finset.powerset_univ]
  apply Finset.sum_le_sum
  intro u _
  have t := open_product hp hh hs (u.sort (· ≤ ·))
  rw [← List.prod_toFinset _ (Finset.sort_nodup _ _),Finset.sort_toFinset] at t
  exact t

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.independent_outputs
