import ProtectedIntegral.Intact

/-! The finite product has one price per original coefficient. Overlap of input lists counts in the sum of rates and does not duplicate a held coordinate in the Jacobian. -/
namespace XuGap.ProtectedIntegral
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open MovingIntegral (Input)
open Filter Topology
variable {J Λ : Type} {s : Finset J} (p : Plan s Λ)

open KernelJets (Variation)
open MeasureTheory
open WickJets (priced)
variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype I] [Fintype Λ]
    {S : Set (I → ℝ)} {x : E} {t D : ℝ} {N : ℕ} {C B : Λ → ℝ}
    (b : Coefficient p) (U : S → Input s) (v : S → E → J → Fin 3 → ℝ)
    (ht : 0 < t) (hd : 0 ≤ D) (hC : ∀ i, Uniform N (p.width i) (C i))
    (hB : ∀ i, 0 ≤ B i)
    (mz : ∀ i, Measurable (fun y => sample p b i (U y)))
    (bd : ∀ i y, p.kind i = .exponent → ‖sample p b i (U y)‖ ≤ B i)
    (mv : ∀ j w, Continuous (fun y => v y w j))
    (dv : ∀ᶠ w in 𝓝 x, ∀ j, ∀ y, HeldChart.speed N w t D (fun r => v y r j))

include ht hd hC hB mz bd mv dv in
theorem vary :
    Variation N x (rate p N D C B) (fun y => bill p b (U y))
      (fun y w => assemble p t b (U y) (v y w)) := by
  unfold rate bill assemble
  apply KernelJets.product
  intro i _
  refine single (p.kind i) (fun y => sample p b i (U y)) (p.uses i)
    (fun j y w => cutoff (p.width i) t (v y w j))
    (charge_nn N hd (hC i).1) (hB i) (mz i) (bd i) (fun j _ w =>
      ((smooth _ _).continuous.comp (mv j w)).measurable) ?_
  filter_upwards [dv] with w h j _ y
  exact price ht hd (hC i) (h j y)

end
end XuGap.ProtectedIntegral
#print axioms XuGap.ProtectedIntegral.vary
