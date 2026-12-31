import ChargeLimit.BornReflect

/-! Directional derivatives of the separated spin line and
inverse powers. No extension through the diagonal is needed. -/
noncomputable section
open Paper Matrix
namespace ChargeLimit.Born
open Cube
variable {x : Space} {k l i j : Fin 4}
open scoped Matrix.Norms.L2Operator ContDiff
variable {μ : Fin 4}

def unit (μ : Fin 4) : Space := EuclideanSpace.single μ 1
def walk (x : Space) (μ : Fin 4) (t : ℝ) := x + t • unit μ
def rad (n : ℕ) (x : Space) := (radius x ^ n)⁻¹

@[simp] lemma walk_zero (x : Space) (μ : Fin 4) : walk x μ 0 = x := by
  simp [walk]

lemma walk_deriv (x : Space) (μ : Fin 4) :
    HasDerivAt (walk x μ) (unit μ) 0 := by
  simpa only [one_smul] using! (((hasDerivAt_id' (0:ℝ)).smul_const (unit μ)).const_add x)

lemma coord_walk (x : Space) (μ i : Fin 4) :
    HasDerivAt (fun t => coord (walk x μ t) i) (delta i μ) 0 := by
  have h : HasDerivAt (fun t : ℝ => x i + t * unit μ i) (unit μ i) 0 := by
    simpa only [one_mul] using! (((hasDerivAt_id' (0:ℝ)).mul_const (unit μ i)).const_add (x i))
  have e : (unit μ i : ℂ) = delta i μ := by
    by_cases h : i = μ <;> simp [unit,EuclideanSpace.single,delta,h]
  rw [← e]
  exact h.ofReal_comp

lemma slash_walk (x : Space) (μ : Fin 4) :
    HasDerivAt (fun t => slash (walk x μ t)) (gamma μ) 0 := by
  have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ =>
    (coord_walk x μ i).smul_const (gamma i))
  simpa [slash,delta,ite_smul] using! h

lemma radius_walk (x : Space) (μ : Fin 4) :
    HasDerivAt (fun t => radius (walk x μ t)) (2*coord x μ) 0 := by
  have h := HasDerivAt.fun_sum (u:=Finset.univ) (fun i _ =>
    (coord_walk x μ i).mul (coord_walk x μ i))
  simp_rw [radius_eq]
  simpa [delta,ite_mul,mul_ite,Finset.sum_add_distrib,two_mul] using! h

lemma rad_walk (hx : x ≠ 0) (μ : Fin 4) (n : ℕ) :
    HasDerivAt (fun t => rad (n+1) (walk x μ t))
      (-2 * ((n:ℂ)+1) * coord x μ * rad (n+2) x) 0 := by
  have h := ((radius_walk x μ).pow (n+1)).inv (by
    simp only [Pi.pow_apply,walk_zero]
    exact pow_ne_zero _ (radius_ne hx))
  simp only [Pi.pow_apply,walk_zero,Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel] at h
  have e : -2 * ((n:ℂ)+1) * coord x μ * rad (n+2) x =
      -(((n:ℂ)+1) * radius x ^ n * (2*coord x μ)) / (radius x ^ (n+1))^2 := by
    unfold rad
    rw [pow_succ,pow_succ]
    field_simp [radius_ne hx]
  rw [e]
  exact h

end ChargeLimit.Born
