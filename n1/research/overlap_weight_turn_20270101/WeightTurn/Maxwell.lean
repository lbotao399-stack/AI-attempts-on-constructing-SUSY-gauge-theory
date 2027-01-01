import WeightTurn.Geometric

/-! The same dilation preserves the radial condition and both equations in Smooth.Free. The real potential and the spinor carry different powers. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter
namespace WeightTurn

abbrev AField := R4 → Fin 3 → ℝ

theorem real_dir (t a : ℝ) (μ : Fin 4) {v : AField} (h : ContDiff ℝ ∞ v) :
    partialD μ (fun x => a • v (space t x)) =
      fun x => (a * t^2) • partialD μ v (space t x) := by
  funext x
  have d := (h.differentiable (by norm_num) (space t x)).hasFDerivAt.comp x
      (space t).hasFDerivAt
  have e := (d.const_smul a).fderiv
  unfold partialD
  change fderiv ℝ (fun y => a • (v ∘ space t) y) x _ = _
  rw [e,ContinuousLinearMap.smul_apply,ContinuousLinearMap.comp_apply]
  change a • fderiv ℝ v _ (t^2 • (Pi.single μ 1 : R4)) = _
  rw [map_smul,smul_smul]

theorem real_s {v : AField} (h : ContDiff ℝ ∞ v) (μ : Fin 4) :
    ContDiff ℝ ∞ (partialD μ v) :=
  (h.fderiv_right (m := ∞) (by norm_num)).clm_apply contDiff_const

theorem free {Φ : Smooth} (f : Φ.Free) (t : ℝ) : (field t Φ).Free where
  radial x c := by
    convert f.radial (space t x) c using 1
    apply Finset.sum_congr rfl
    intro a _
    change x a * (t^2 * Φ.A a (space t x) c) = t^2 * x a * Φ.A a (space t x) c
    ring
  maxwell ν x := by
    have h (μ : Fin 4) : (fun y => partialD μ ((field t Φ).A ν) y -
        partialD ν ((field t Φ).A μ) y) =
        fun y => (t^2*t^2) • ((fun z => partialD μ (Φ.A ν) z -
          partialD ν (Φ.A μ) z) (space t y)) := by
      simp only [field, real_dir t _ _ (Φ.A_smooth _),smul_sub]
    simp only [h]
    simp_rw [real_dir t _ _ ((real_s (Φ.A_smooth ν) _).sub (real_s (Φ.A_smooth _) _))]
    rw [← Finset.smul_sum,f.maxwell,smul_zero]
  dirac k α x := by
    have h (μ β : Fin 4) : partialD μ ((field t Φ).ψ k β) x =
        ((t:ℂ)^3 * (t:ℂ)^2) • partialD μ (Φ.ψ k β) (space t x) := by
      change partialD μ (fun y => (t:ℂ)^3 • pullVec t (Φ.ψ k β) y) x = _
      rw [partialD_smul _ (pull_s _ (Φ.ψ_smooth k β)),pull_partial _ _ (Φ.ψ_smooth k β)]
      exact smul_smul _ _ _
    simp only [h, smul_comm (XuGap.ActualFiniteSU2OverlapU01.gammaSpin _ _ _) ((t:ℂ)^3 * (t:ℂ)^2),
      ← Finset.smul_sum]
    rw [f.dirac,smul_zero]

end WeightTurn

#print axioms WeightTurn.real_dir
#print axioms WeightTurn.real_s
#print axioms WeightTurn.free
