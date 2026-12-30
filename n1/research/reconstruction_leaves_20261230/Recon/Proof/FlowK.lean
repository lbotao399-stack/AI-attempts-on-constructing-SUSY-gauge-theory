import Recon.Compose.Free
import Recon.Proof.FlowKPure

/-!
# The node `FlowK`

`flowK_pure` is the integral; here it passes through the projection on the fields of dimension at most twelve.
-/

noncomputable section

open MeasureTheory Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

/-- **The node `FlowK`.** -/
theorem flowK (ck : ContractK) (sr : Sphere) (pp : PropPlus) (int : Integral) (os : OpeStable) (sp : Split) (gr : Grade) (co : Colour)
    (sc : Special) : FlowK := by
  obtain ⟨κ, κ0, s⟩ := sph_of sr
  refine ⟨κ, κ0, fun e v x y z₀ he hv => sub_eq_zero.1 (Sl2.dual_zero fun ℓ => ?_)⟩
  rw [map_sub, sub_eq_zero]
  have VP : inc 10 v ∈ Pol := low_pol (inc_low v)
  have hr : red (inc 10 v) = inc 10 v := by rw [hv]; simp only [map_add, map_smul, sc.U.2, sc.G.2, sc.P.2]
  have key (α u) : red (inc 12 (pr 12 (ope 12 u (Q α sK) (inc 10 v)))) = inc 12 (pr 12 (sF α 12 u (inc 10 v))) := by
    rw [red_pr sp gr co (os 12 u _ (q_pol gr co (low_pol sc.K.1)) _ VP), ck α 12 u _ hr]; rfl
  refine ((int _ 9 10 12 e v (ℓ ∘ₗ red.toLinearMap ∘ₗ inc 12)).2).trans ?_
  have f := flowK_pure cut' s pp 12 x y z₀ (ℓ ∘ₗ inc 12 ∘ₗ pr 12)
  rw [← hv] at f
  simp only [LinearMap.comp_apply] at f
  rw [inc_pr sc.S2] at f
  rw [map_smul, smul_eq_mul, ← f]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  change ℓ (red (inc 12 ((MvPolynomial.X 1 : MvPolynomial (Fin 2) ℂ).eval (z u) •
    pr 12 (dcut 0 u • ope 12 u (Q 1 (inc 9 e)) (inc 10 v) - dcut 1 u • ope 12 u (Q 0 (inc 9 e)) (inc 10 v))))) = _
  simp only [he, map_smul, map_sub, key, smul_eq_mul, MvPolynomial.eval_X]

example : ContractK → Sphere → PropPlus → Integral → OpeStable → Split → Grade → Colour → Special → FlowK := flowK

end Recon.Free
#print axioms Recon.Free.flowK
