import TargetPlaneJets.Wave

/-! An exact finite increment in Schwartz space proves each full Fréchet derivative formula after an arbitrary joint distribution. -/

namespace TargetPlaneJets
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open TargetGradedClusters
variable {d r : ℕ}
variable (χ : Test d) (hc : HasCompactSupport ⇑χ)
  {b : Fin r → Chart d → ℝ} (hb : ∀ i, ContDiff ℝ ∞ (b i))

theorem exponential_difference (b : Fin r → Chart d → ℝ)
    (l : List (Fin r)) (p h : Chart r) (x : Chart d) :
    amplitude b (p+h) l x - amplitude b p l x =
      ∑ i, (h i : ℂ) * sec b l i p h x := by
  have q := quotient_mul (exponent b h x)
  calc
    _ = amplitude b p l x * (exponent b h x * expQuot (exponent b h x)) := by
      rw [q]
      simp only [amplitude,exponent_add,Complex.exp_add]
      ring
    _ = _ := by
      conv_lhs => rhs; lhs; unfold exponent
      rw [Finset.sum_mul,Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [sec,amplitude,factor,List.map_cons,List.prod_cons]
      ring

theorem increment (l : List (Fin r)) (p h : Chart r) :
    wave χ hc hb l (p+h) - wave χ hc hb l p =
      ∑ i, (h i : ℂ) • piece χ hc hb l i p h := by
  ext x
  change wave χ hc hb l (p+h) x - wave χ hc hb l p x = _
  simp only [sum_apply,smul_apply,smul_eq_mul,piece,wave,dress_apply]
  rw [← mul_sub,exponential_difference,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem box_derivative (T : Test d →L[ℂ] ℂ) (l : List (Fin r)) (p : Chart r) :
    HasFDerivAt (fun h => T (wave χ hc hb l h))
      (gradient (fun i => T (wave χ hc hb (i::l) p))) p := by
  let D := fun h i => T (piece χ hc hb l i p h)
  have d : Continuous (fun h => gradient (D h)) :=
    gradient_cont (F:=D) (fun i => T.continuous.comp (piece_cont χ hc hb l i p))
  have a := operator_derivative (fun h => T (wave χ hc hb l h)) p
    (fun h => gradient (D h)) d.continuousAt (by
      intro h
      rw [← map_sub,increment,map_sum,gradient_apply]
      simp only [map_smul,smul_eq_mul,D])
  simpa only [D,at_zero] using a

end
end TargetPlaneJets

#print axioms TargetPlaneJets.exponential_difference
#print axioms TargetPlaneJets.increment
#print axioms TargetPlaneJets.box_derivative
