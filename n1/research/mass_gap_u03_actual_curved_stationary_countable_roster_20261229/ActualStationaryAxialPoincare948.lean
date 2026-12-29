import XuGap.ActualStationaryAxialLocalBound948

/-! Global axial estimate from the original finite patch overlap.
Multiplicity is a geometric finite incidence bound, not a scaling assumption
on gauge fields. The scalar local bound is from the actual finite roster. -/
noncomputable section
namespace XuGap.ActualStationaryAxialPoincare948
open scoped BigOperators
variable {E F : Type*} [Fintype E] [Fintype F] [DecidableEq F]

theorem global_bound (edge row : E→ℝ) (curl : F→ℝ)
    (patch : E→Finset F) (B : ℝ) (J : ℕ)
    (he : ∀ e,0≤edge e)
    (hl : ∀ e,edge e≤row e+B*Real.sqrt (∑ f∈patch e,curl f^2))
    (hm : ∀ f, (Finset.univ.filter (fun e=>f∈patch e)).card≤J) :
    ∑ e,edge e^2 ≤ 2*(∑ e,row e^2)+2*B^2*J*(∑ f,curl f^2) := by
  classical
  have hlocal(e:E) : edge e^2≤2*row e^2+2*B^2*(∑ f∈patch e,curl f^2) := by
    have hs : 0≤∑ f∈patch e,curl f^2:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
    have hq := Real.sq_sqrt hs
    have hh := pow_le_pow_left₀ (he e) (hl e) 2
    nlinarith [sq_nonneg (row e-B*Real.sqrt (∑ f∈patch e,curl f^2))]
  have hs : (∑ e,∑ f∈patch e,curl f^2)≤J*(∑ f,curl f^2) := by
    have heq (e:E) : (∑ f∈patch e,curl f^2) = ∑ f:F,if f∈patch e then curl f^2 else 0 := by
      rw [←Finset.sum_filter]
      simp
    simp_rw [heq]
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro f _
    rw [←Finset.sum_filter,Finset.sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm f) (sq_nonneg _)
  calc
    _≤∑ e,(2*row e^2+2*B^2*(∑ f∈patch e,curl f^2)) := Finset.sum_le_sum (fun e _=>hlocal e)
    _ = 2*(∑ e,row e^2)+2*B^2*(∑ e,∑ f∈patch e,curl f^2) := by simp [Finset.sum_add_distrib,Finset.mul_sum]
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hs (show 0≤2*B^2 by positivity)]

end XuGap.ActualStationaryAxialPoincare948
end
#print axioms XuGap.ActualStationaryAxialPoincare948.global_bound
