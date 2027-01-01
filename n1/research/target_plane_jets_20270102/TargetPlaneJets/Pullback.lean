import TargetPlaneJets.Truncate
import TargetPlaneJets.Sector

/-! Equation (13) as an exact equality of finite Taylor polynomials on the freely parametrized conserved planes. -/

namespace TargetPlaneJets
noncomputable section
open Filter Topology
open scoped SchwartzMap ContDiff
open TargetGradedClusters
variable {d r : ℕ}
open Finset
def ray (p : Chart d) : ℝ →L[ℝ] Chart d :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight p

def jet (h : ℤ) (W : Chart d → ℂ) (p : Chart d) :=
  through h fun i => iteratedFDeriv ℝ i W 0 (fun _ => p) / (i.factorial:ℂ)

def RegularFactor (k : ℕ) (P : Chart d → ℂ) : Prop :=
  ContDiff ℝ ∞ P ∧ ∀ s : ℝ, ∀ p, P (s • p) = P p * (s:ℂ)^k

theorem along (h : ℤ) {W : Chart d → ℂ} (s : ContDiff ℝ ∞ W) (p : Chart d) :
    jet h W p = through h (fun i => coefficient i (W ∘ ray p)) := by
  unfold jet through
  refine sum_congr rfl fun i _ => ?_
  have g := contDiff_infty.mp s i
  have u := (ray p).iteratedFDeriv_comp_right g 0 (i:=i) le_rfl
  simp only [coefficient,iteratedDeriv_eq_iteratedFDeriv,u,map_zero,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  simp [ray]

theorem pullback (h : ℤ) {k : ℕ} {P : Chart d → ℂ} (hp : RegularFactor k P)
    (L : Chart d →L[ℝ] Chart r) {W : Chart r → ℂ} (s : ContDiff ℝ ∞ W)
    (p : Chart d) :
    jet h (fun v => P v * W (L v)) p = P p * jet (h-k) W (L p) := by
  have w : ContDiff ℝ ∞ (fun v => P v * W (L v)) := hp.1.mul (s.comp L.contDiff)
  rw [along h w,along _ s]
  have e : (fun v => P v * W (L v)) ∘ ray p =
      fun t => P p * (monomial k * (W ∘ ray (L p))) t := by
    funext t
    change P (t • p) * W (L (t • p)) = P p * ((t:ℂ)^k * W (t • L p))
    rw [hp.2,map_smul,mul_assoc]
  rw [e]
  exact fixed_degree h k (P p) (s.comp (ray (L p)).contDiff)

end
end TargetPlaneJets

#print axioms TargetPlaneJets.ray
#print axioms TargetPlaneJets.jet
#print axioms TargetPlaneJets.RegularFactor
#print axioms TargetPlaneJets.along
#print axioms TargetPlaneJets.pullback
