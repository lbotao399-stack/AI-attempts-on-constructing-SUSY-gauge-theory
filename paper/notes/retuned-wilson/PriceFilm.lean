import PriceExtension
import PriceCap
import Mathlib.Analysis.Calculus.Deriv.Star

/-! # Analytic dependence of the initial Wilson activities along complex curves -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6500
set_option synthInstance.maxSize 24000
noncomputable section
namespace Paper.Occupied
open YM YM.RG YM.Lattice YM.Wilson YM.WilsonStartup YM.WilsonStartup.Start
open YM.CF YM.CF.Cube YM.CF.Scree YM.CF.Skye YM.CF.Tulip YM.CF.Py.Rate
open scoped YM.CF.Mew ComplexConjugate Matrix.Norms.L2Operator
attribute [local instance] opCStarAlgebra

/-- The two combinations are holomorphic on the original and reflected domains respectively. -/
theorem priceFilm_pair {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (p : ℂ → Pair E) (h : Differentiable ℂ (fun z => Pair.plus (p z)))
    (hr : ∀ z : ℂ, Pair.minus (p (conj z)) = Pair.plus (p z))
    {S : Set ℂ} (hS : IsOpen S) {b : ℂ → ℂ} (hb : DifferentiableOn ℂ b S) :
    Holo S (p ∘ b) := by
  constructor
  · exact h.comp_differentiableOn hb
  · have hh : DifferentiableOn ℂ (conj ∘ b ∘ conj) (conj ⁻¹' S) := by
      intro z hz
      exact (differentiableAt_conj_conj_iff.mpr
        (hb.differentiableAt (hS.mem_nhds (show conj z ∈ S from hz)))).differentiableWithinAt
    apply (h.comp_differentiableOn hh).congr
    intro z _
    simpa only [Function.comp_apply,starRingEnd_self_apply] using hr (conj (b (conj z)))

/-- The regular activity is affine, and the dependence on the compulsory
large-field charge is exactly exponential. No choice of logarithm on the
large-field region is required. -/
theorem priceFilm {n : Side} (D : Clip) (a : BudgetPoint) (f r : ℝ → ℝ)
    {S : Set ℂ} (hs : IsOpen S) {b : ℂ → ℂ} (hb : DifferentiableOn ℂ b S) :
    HoloCorr S ((priceStart (n:=n) D a f r) ∘ b) := by
  constructor
  · intro X V
    let p := fun z : ℂ =>
      ((priceStart D a f r z).1.1 X V, (priceStart D a f r z).2.1 X V)
    refine priceFilm_pair p (priceInk_entire f (1-D.direct) X V) ?_ hs hb
    intro z
    exact (priceInk_conjugate f (1-D.direct) X V z).trans
      (priceInk_complex f (1-D.direct) X V z).symm
  · intro X V
    let p := fun z : ℂ =>
      ((priceStart D a f r z).1.2 X V, (priceStart D a f r z).2.2 X V)
    exact priceFilm_pair p (pricePhase_entire r D a X V)
      (pricePhase_conjugate r D a X V) hs hb

end Paper.Occupied
