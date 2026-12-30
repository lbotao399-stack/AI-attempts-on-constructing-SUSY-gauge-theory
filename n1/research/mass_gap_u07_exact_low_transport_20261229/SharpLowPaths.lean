import XuGap.SharpLowVariance
import XuGap.Sprint07PathObserver

/-!
# Exact variance identity, with the physical wave still present
-/

noncomputable section
open XuGap.Sprint07.Actual XuGap.ActualFiniteSU2OverlapU01
namespace XuGap.SharpLow

variable {n m : ℕ} {A : Type*} [Fintype A]
    (p : Site m → Site n × A → ℝ)
    (T : Site m → Site n × A → Fibre →ₗᵢ[ℂ] Fibre)
    (b σ : ℝ)

def values (v : Fine n) (r : Site m) (a : Site n × A) : Fibre :=
  T r a (site a.1 v)

theorem mean_square (v : Fine n) (r : Site m) :
    ‖site r (retained p T b σ v)‖^2 = σ^2 * (b^4 * ‖mean (p r) (values T v r)‖^2) := by
  rw [retained_site,norm_smul,Complex.norm_real,Real.norm_eq_abs,mul_pow,sq_abs]
  change (σ * b^2)^2 * ‖mean (p r) (values T v r)‖^2 = _
  ring

theorem endpoints (hc : ∀ t, b^4 * (∑ r, ∑ o, p r (t,o)) = 1) (a : Site n → ℝ) :
    b^4 * (∑ r, ∑ i, p r i * a i.1) = ∑ t, a t := by
  simp_rw [Fintype.sum_prod_type (fun i : Site n × A => p _ i * a i.1)]
  rw [Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  simp only [← Finset.sum_mul,← mul_assoc,hc,one_mul]

theorem path_square (hc : ∀ t, b^4 * (∑ r, ∑ o, p r (t,o)) = 1) (v : Fine n) :
    b^4 * (∑ r, ∑ i, p r i * ‖values T v r i‖^2) = ‖v‖^2 := by
  simp only [values,LinearIsometry.norm_map]
  rw [site_norm v]
  exact endpoints p b hc (fun t => ‖site t v‖^2)

def cost (v : Fine n) := b^4 * ∑ r, spread (p r) (values T v r)

theorem deficit (hc : ∀ t, b^4 * (∑ r, ∑ o, p r (t,o)) = 1) (v : Fine n) :
    σ^2 * ‖v‖^2 - ‖retained p T b σ v‖^2 = σ^2 * cost p T b v := by
  unfold cost spread
  rw [Finset.sum_sub_distrib,mul_sub,path_square p T b hc,site_norm (retained p T b σ v)]
  simp_rw [mean_square p T b σ]
  rw [← Finset.mul_sum,← Finset.mul_sum,mul_sub]

#print axioms XuGap.SharpLow.values
#print axioms XuGap.SharpLow.mean_square
#print axioms XuGap.SharpLow.endpoints
#print axioms XuGap.SharpLow.path_square
#print axioms XuGap.SharpLow.cost
#print axioms XuGap.SharpLow.deficit

end XuGap.SharpLow
