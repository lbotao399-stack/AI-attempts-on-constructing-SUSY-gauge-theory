import TargetPlaneJets.Reduced

/-! Exact scaling at a fixed box, including repeated derivatives in one direction. No translation factor enters the derivative bound on the reduced test. -/

namespace TargetPlaneJets
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open TargetGradedClusters
variable {d r : ℕ}
variable (χ : Test d) (hc : HasCompactSupport ⇑χ)
  {b : Fin r → Chart d → ℝ} (hb : ∀ i, ContDiff ℝ ∞ (b i))
def shift (b : Fin r → Chart d → ℝ) (z : Chart r) (i : Fin r) (x : Chart d) := z i + b i x

include hb in
theorem shift_smooth (z : Chart r) (i : Fin r) :
    ContDiff ℝ ∞ (shift b z i) := contDiff_const.add (hb i)

def params (z : Chart r) (R : ℝ) (p : Chart r) : Parameters r :=
  (fun i => z i/R,R⁻¹,p)

theorem shift_phase (b : Fin r → Chart d → ℝ) (z p : Chart r) (x : Chart d) :
    exponent (shift b z) p x = exponent (fun i _ => z i) p x + exponent b p x := by
  simp only [exponent,letter,shift,Complex.ofReal_add,mul_add,Finset.sum_add_distrib]

theorem shift_factor (b : Fin r → Chart d → ℝ) (z : Chart r) {R : ℝ} (v : 0 < R)
    (l : List (Fin r)) (x : Chart d) :
    factor (shift b z) l x = (R:ℂ)^l.length *
      factor (fun i y => z i/R + R⁻¹ * b i y) l x := by
  induction l with
  | nil => simp [factor]
  | cons i l ih =>
    have q : letter (shift b z) i x =
        R * letter (fun j y => z j/R + R⁻¹ * b j y) i x := by
      simp only [shift,letter,Complex.ofReal_add,Complex.ofReal_div,
        Complex.ofReal_mul,Complex.ofReal_inv]
      have vr : (R : ℂ) ≠ 0 := by exact_mod_cast v.ne'
      field_simp [vr]
    change letter _ i x * factor _ l x = _ * (letter _ i x * factor _ l x)
    rw [q,ih,List.length_cons,pow_succ]
    ring

theorem scaled (z p : Chart r) {R : ℝ} (v : 0 < R) (l : List (Fin r)) :
    wave χ hc (shift_smooth hb z) l p =
      ((R:ℂ)^l.length * Complex.exp (exponent (fun i (_ : Chart d) => z i) p 0)) •
        core χ hc hb l (params z R p) := by
  ext x
  simp only [smul_apply,smul_eq_mul,wave,core,dress_apply,profile,amplitude,params,
    shift_factor b z v,shift_phase,Complex.exp_add]
  have h : exponent (fun i (_ : Chart d) => z i) p x =
      exponent (fun i (_ : Chart d) => z i) p 0 := rfl
  rw [h]
  ring

end
end TargetPlaneJets

#print axioms TargetPlaneJets.shift
#print axioms TargetPlaneJets.shift_smooth
#print axioms TargetPlaneJets.params
#print axioms TargetPlaneJets.shift_phase
#print axioms TargetPlaneJets.shift_factor
#print axioms TargetPlaneJets.scaled
