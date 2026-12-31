import GapFromTarget.Dictionary.Data

/-!
# The mass gap of the sector passes to the theory of the target

The theory `T'` of the target is a part of the sector `F`, by an isometry `i` that commutes with the translations.
-/

noncomputable section
open Complex MeasureTheory Filter Matrix GoT GoT.Theory
open Paper (Space Field IsChargeSequence)
open TargetReconstruction (Ops Wightman Regular ChargeLaws TargetLabels unit current)
open LatticeGap LatticeDag.Action
open scoped Topology InnerProductSpace SchwartzMap ContDiff ComplexConjugate

namespace GapFromTarget.Dictionary.Sector

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {d : Fin 4 → V →ₗ[ℂ] V} {δ δstar : Fin 2 → V →ₗ[ℂ] V} {F : TargetReconstruction.Theory V}
  (S : Sector o d δ δstar F) (j : (Field → ℂ) →ₗ[ℂ] V) (N : Names V)

private theorem lorentzForm_pt (p x : E4) :
    Paper.lorentzForm (pt p) (pt x) = x 0 * p 0 - ∑ k : Fin 3, x k.succ * p k.succ := by
  simp [Paper.lorentzForm, Paper.metric, Fin.sum_univ_four, Fin.sum_univ_three, pt_apply, point]
  ring

theorem gapped (gap : MassGap (S.theory j N)) (T' : Paper.QuantumTheory) (i : T'.H →ₗᵢ[ℂ] F.H) (vacuum : i T'.vacuum = F.vacuum)
    (trans : ∀ a ψ, i (T'.poincare a 1 ψ) = F.poincare a 1 (i ψ)) (domain : ∀ ψ ∈ T'.domain, i ψ ∈ F.domain)
    (smooth : ∀ μ, ∀ ψ ∈ T'.domain, DifferentiableAt ℝ (fun t : ℝ => T'.poincare (t • EuclideanSpace.single μ 1) 1 ψ) 0) : Gapped T' := by
  obtain ⟨m, hm, spectrum, energy⟩ := gap
  refine ⟨m, hm, ?_, ?_⟩
  · intro f hf ψ
    let h : GoT.Test := SchwartzMap.compCLMOfContinuousLinearEquiv ℂ pt.toContinuousLinearEquiv f
    let g := fun p : Space => ∫ a : Space, exp (I * Paper.lorentzForm p a) * f a
    have symbol_eq (p : E4) : PoincareRep.symbol h p = g (pt p) := by
      refine Eq.trans ?_ (pt.measurePreserving.integral_comp pt.toHomeomorph.measurableEmbedding
        (fun a : Space => exp (I * Paper.lorentzForm (pt p) a) * f a))
      unfold PoincareRep.symbol
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [lorentzForm_pt]
      exact mul_comm (h x) _
    have support : Set.MapsTo pt (Function.support (PoincareRep.symbol h)) (Function.support g) := by
      intro p hp
      change g (pt p) ≠ 0
      rw [← symbol_eq]
      exact hp
    have disj : Disjoint (tsupport (PoincareRep.symbol h)) (GoT.gapped m) := by
      refine Set.disjoint_left.mpr fun p hp hgap =>
        Set.disjoint_left.mp hf (support.closure pt.continuous hp) ?_
      rcases hgap with rfl | ⟨ht, hs⟩
      · exact Or.inl (map_zero pt)
      · refine Or.inr ⟨ht, ?_⟩
        rw [lorentzForm_pt]
        simpa only [spaceSq, pow_two] using hs
    apply i.injective
    rw [map_zero, ← i.integral_comp_comm,
      ← pt.measurePreserving.integral_comp pt.toHomeomorph.measurableEmbedding]
    simp only [map_smul, trans]
    exact spectrum h disj (i ψ)
  · intro ψ hψ horth
    let v : F.domain := ⟨i ψ, domain ψ hψ⟩
    have hperp : ⟪F.vacuum, i ψ⟫_ℂ = 0 := by
      rw [← vacuum, i.inner_map_map, horth]
    have bound := energy (S.e v) hperp
    change m * ‖i ψ‖ ^ 2 ≤ (⟪i ψ, ((rep S.wightman).P 0 (S.e v) : F.H)⟫_ℂ).re at bound
    have hP : ((rep S.wightman).P 0 (S.e v) : F.H) = F.momentum 3 (i ψ) :=
      Dictionary.momentum S.wightman S.regular 0 v
    have hi : i (T'.momentum 3 ψ) = F.momentum 3 (i ψ) := by
      unfold Paper.QuantumTheory.momentum TargetReconstruction.Theory.momentum
      rw [map_smul]
      congr 1
      have hd := (i.toContinuousLinearMap.restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt
        0 (smooth 3 ψ hψ).hasDerivAt
      change HasDerivAt (fun t : ℝ => i (T'.poincare (t • EuclideanSpace.single 3 1) 1 ψ)) _ 0 at hd
      simp only [trans] at hd
      exact hd.deriv.symm
    rw [i.norm_map, hP, ← hi, i.inner_map_map] at bound
    exact bound

end GapFromTarget.Dictionary.Sector
