import RetainedPaths.IndividualBudgets
import SignedRows.TableScale

/-! Scale each occurrence separately in both positions of the pair table. This identity applies even to selected outputs with different field readings. -/
namespace XuGap.RetainedPaths
noncomputable section
open scoped BigOperators
open SignedRows
open ActualWickTablePolynomial851
variable {Ω Y : Type} {n : ℕ} [LinearOrder Y] [Fintype Y]
variable (a : Ω → Fin n → Y → ℂ) (c : Ω → Fin n → Fin n → ℂ)

theorem rescaled {d q s r : Fin n → ℝ} {p : Fin n → Y → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (hd : ∀ i, 0 < d i)
    (hp : ∀ i y, 0 ≤ p i y) (ha : ∀ x i y, d i * ‖a x i y‖ ≤ p i y)
    (hs : ∀ i, ∑ y, p i y ≤ s i)
    (hc : ∀ x i, ∑ j, (d i*d j*‖c x i j‖)^2 ≤ (q i)^2)
    (cost : ∀ i, Real.sqrt (1+(q i)^2) * (1+h*s i) ≤ d i * r i)
    (x : Finset Y → Ω) :
    (∑ y : Finset Y, h^y.card * ‖actualTableRead (fun _ => (Finset.univ : Finset Y).toList)
      (a (x y)) (c (x y)) (List.finRange n) y‖) ≤ ∏ i, r i := by
  let A := fun x i y => (d i:ℂ)*a x i y
  let C := fun x i j => ((d i:ℂ)*(d j:ℂ))*c x i j
  have ha' (x i y) : ‖A x i y‖ ≤ p i y := by
    rw [show A x i y = (d i:ℂ)*a x i y from rfl,norm_mul,Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (hd _)]
    exact ha x i y
  have hc' (x i) : ∑ j, ‖C x i j‖^2 ≤ (q i)^2 := by
    simp only [C,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hd _)]
    exact hc x i
  have r0 (i : Fin n) : 0 ≤ s i := (Finset.sum_nonneg (fun j _ => hp i j)).trans (hs i)
  have t := (independent_outputs A C hp ha' hs hc' hh x).trans
    (Finset.prod_le_prod (g := fun i => d i*r i)
      (fun i _ => mul_nonneg (Real.sqrt_nonneg _) (add_nonneg zero_le_one (mul_nonneg hh (r0 i))))
      (fun i _ => cost i))
  unfold A C at t
  simp only [scale_fin _ _ _ (fun i => (d i:ℂ)),norm_mul,norm_prod,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (hd _),mul_left_comm _ (∏ i, d i),← Finset.mul_sum] at t
  rw [Finset.prod_mul_distrib] at t
  exact le_of_mul_le_mul_left t (Finset.prod_pos (fun i _ => hd i))

end
end XuGap.RetainedPaths
#print axioms XuGap.RetainedPaths.rescaled
