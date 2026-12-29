import CommonRing.SphereEntry

/-! On s = 1 the Hessian of the free line in holomorphic directions is
2 (p_j s) (p_i s). Antisymmetrize against the two derivatives of s.
The coefficients refer to individual Taylor slots, before any sector is selected. -/
noncomputable section
open MeasureTheory
open scoped ComplexConjugate
namespace XuGap.NativeSchwartz
set_option maxHeartbeats 1800000

attribute [local instance] CurlSphere.ms CurlSphere.prob
variable (S : CurlSphere)

def CurlSphere.kernel (i : Fin 2) (x : S.X) : ℂ :=
  (-S.z 1 x) * (2 * conj (S.z 1 x) * conj (S.z i x)) -
     S.z 0 x * (2 * conj (S.z 0 x) * conj (S.z i x))

theorem CurlSphere.reduce (i : Fin 2) (x : S.X) :
    S.kernel i x = -2 * conj (S.z i x) := by
  unfold CurlSphere.kernel
  linear_combination (-2 * conj (S.z i x)) * S.unit x

theorem CurlSphere.zero (i : Fin 2) : (∫ x, S.kernel i x ∂S.μ) = 0 := by
  simp_rw [S.reduce,integral_const_mul,S.odd,mul_zero]

theorem CurlSphere.holomorphic (i j : Fin 2) :
    (∫ x, S.kernel i x * S.z j x ∂S.μ) = if i = j then -1 else 0 := by
  have h (x) : S.kernel i x * S.z j x = -2 * (S.z j x * conj (S.z i x)) := by
    rw [S.reduce]
    ring
  simp_rw [h,integral_const_mul]
  by_cases he : i = j
  · subst j
    rw [S.diagonal,if_pos rfl]
    norm_num
  · rw [S.off _ _ (Ne.symm he),if_neg he,mul_zero]

theorem CurlSphere.antiholomorphic (i j : Fin 2) :
    (∫ x, S.kernel i x * conj (S.z j x) ∂S.μ) = 0 := by
  simp_rw [S.reduce,mul_assoc,integral_const_mul,S.opposite,mul_zero]

def CurlSphere.expansion (i : Fin 2) (v : ℂ) (w y : Fin 2 → ℂ) : ℂ :=
  v * (∫ x, S.kernel i x ∂S.μ) +
    w 0 * (∫ x, S.kernel i x * S.z 0 x ∂S.μ) +
    w 1 * (∫ x, S.kernel i x * S.z 1 x ∂S.μ) -
    y 0 * (∫ x, S.kernel i x * conj (S.z 1 x) ∂S.μ) +
    y 1 * (∫ x, S.kernel i x * conj (S.z 0 x) ∂S.μ)

theorem CurlSphere.expansion_eq (i : Fin 2) (v : ℂ) (w y : Fin 2 → ℂ) :
    S.expansion i v w y = -w i := by
  rcases (show i = 0 ∨ i = 1 from by fin_cases i <;> decide) with rfl|rfl <;>
    simp [CurlSphere.expansion,S.zero,S.holomorphic,S.antiholomorphic]

#print axioms XuGap.NativeSchwartz.CurlSphere.kernel
#print axioms XuGap.NativeSchwartz.CurlSphere.reduce
#print axioms XuGap.NativeSchwartz.CurlSphere.zero
#print axioms XuGap.NativeSchwartz.CurlSphere.holomorphic
#print axioms XuGap.NativeSchwartz.CurlSphere.antiholomorphic
#print axioms XuGap.NativeSchwartz.CurlSphere.expansion
#print axioms XuGap.NativeSchwartz.CurlSphere.expansion_eq
end XuGap.NativeSchwartz
