import TargetReconstruction.Current.Nodes
import TargetReconstruction.Cone.Star

/-!
# Variations commute with derivatives, and the adjoint variation twice, up to labels without a field
-/

namespace TargetReconstruction.Current
open Complex Filter Function Paper Cone Cone.Words
open scoped Topology ContDiff ComplexConjugate

/-- Moving one point twice evaluates the symmetric second derivative of the correlation. -/
theorem commuteNode : CommuteNode := by
  intro V _ _ o G d E hd μ ν v
  apply same_iff.mpr
  intro k i u x hx
  let f (w : V) (p : Fin k → Space) := G k p (update u i w)
  let a (ρ : Fin 4) : Fin k → Space := Pi.single i (axis ρ)
  have smooth (w : V) {p : Fin k → Space} (hp : Injective p) : ContDiffAt ℝ ∞ (f w) p :=
    (E.smooth k _).contDiffAt (openInj hp)
  have first (ρ : Fin 4) (w : V) {p : Fin k → Space} (hp : Injective p) :
      f (d ρ w) p = fderiv ℝ (f w) p (a ρ) := by
    have move (t : ℝ) : update p i (p i + t • axis ρ) = p + t • a ρ := by
      funext n
      by_cases h : n = i
      · subst n; simp [a]
      · simp [a, h]
    have h := hd ρ w k i u p hp
    simp only [move] at h
    exact h.unique (((smooth w hp).differentiableAt (by simp)).hasFDerivAt.hasLineDerivAt (a ρ))
  have two : (2 : WithTop ℕ∞) ≤ ∞ := WithTop.coe_le_coe.mpr (show (2 : ℕ∞) ≤ ⊤ from le_top)
  have second (ρ σ : Fin 4) :
      f (d ρ (d σ v)) x = fderiv ℝ (fderiv ℝ (f v)) x (a ρ) (a σ) := by
    have he : f (d σ v) =ᶠ[𝓝 x] fun p => fderiv ℝ (f v) p (a σ) :=
      (openInj hx).mono fun _ hp => first σ v hp
    have h := ((smooth v hx).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp)
    rw [first ρ _ hx, he.fderiv_eq, fderiv_clm_apply h (differentiableAt_const _)]
    simp
  exact (second μ ν).trans (((smooth v hx).isSymmSndFDerivAt (by simpa using two) (a μ) (a ν)).trans
    (second ν μ).symm)

/-- The Pauli matrices and the identity are Hermitian. -/
private theorem conjSigma (ν : Fin 4) (α β : Fin 2) :
    conj (sigma ν β α) = sigma ν α β := by
  have negI : conj (-I) = I := by rw [map_neg, conj_I, neg_neg]
  fin_cases ν <;> fin_cases α <;> fin_cases β <;>
    first | exact map_zero (starRingEnd ℂ) | exact map_one (starRingEnd ℂ)
          | exact conj_I | exact negI | exact (show conj (-1) = -1 by rw [map_neg, map_one])

/-- Conjugating the ratio of weights gives one reflection sign for each index. -/
private theorem conjRatio (μ ν : Fin 4) :
    conj (weight μ / (8 * weight ν)) =
      ((if μ = 3 then -1 else 1) * (if ν = 3 then -1 else 1) : ℂ) *
        (weight μ / (8 * weight ν)) := by
  by_cases h : μ = 3 <;> by_cases g : ν = 3 <;> simp [weight, h, g, map_ofNat, neg_div, div_neg_eq_neg_div]

/-- Taking the adjoint exchanges the two variations after swapping the spinor indices. -/
theorem adjointNode : AdjointNode := by
  intro V _ _ o j d δ z y G E _ odd μ ν
  have adj (α β : Fin 2) :
      o.adjointVariation (δ β) (currentOf j z y μ α) =
        o.star (δ β (o.star (currentOf j z y μ α))) := by
    simp only [Ops.adjointVariation, LinearMap.neg_apply, LinearMap.comp_apply, odd, map_neg, neg_neg]
  apply same_iff.mpr
  intro k i u x hx
  rw [variationTensor, map_smulₛₗ, conjRatio, ← mul_smul]
  simp only [map_sum, map_smulₛₗ, map_add, adj, conjSigma, MultilinearMap.map_update_smul,
    MultilinearMap.map_update_sum, MultilinearMap.map_update_add]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun β _ => ?_
  rw [eqSlot (E.star_star _) hx, add_comm]

end TargetReconstruction.Current
