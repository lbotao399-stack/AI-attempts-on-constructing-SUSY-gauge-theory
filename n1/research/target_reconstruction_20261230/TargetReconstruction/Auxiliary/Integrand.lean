import TargetReconstruction.Statements.AuxiliarySplit

namespace TargetReconstruction.Step05
open Matrix Complex Paper
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {N : ℕ+}

private lemma continuous_wilson_cfc {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun U : GaugeField N => cfc f (hermitianWilson (seam N) U) := by
  letI : CStarAlgebra (FieldOp N) := YM.CF.opCStarAlgebra
  refine (hermitian_continuous (seam N)).cfc_of_mem_nhdsSet f
    (s := Set.univ) Filter.univ_mem ?_ hf.continuousOn
  intro U
  rw [← hermitian_is]
  exact (YM.CF.Lat.frame adjointHom U (seam N)).selfadjoint

private lemma continuous_aux_matrix (u m : ℝ) :
    Continuous fun U : GaugeField (N*2) =>
      onSpin chargeConj * auxOperator u m (fermionLinks U) := by
  have h : Continuous fun x : ℝ => u*x/2 := by fun_prop
  have ht : Continuous fun x : ℝ => Real.tanh (u*x/2) := by
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact (Real.continuous_sinh.comp h).div (Real.continuous_cosh.comp h)
      fun _ => (Real.cosh_pos _).ne'
  have hc := (continuous_wilson_cfc (N := N) ht).comp links_continuous
  unfold auxOperator
  exact continuous_const.mul (continuous_const.add
    ((continuous_const.add (continuous_const.mul hc)).const_smul (1/2 : ℝ)))

private lemma continuous_aux_weight (u : ℝ) :
    Continuous fun U : GaugeField (N*2) => (auxWeight u (fermionLinks U) : ℂ) := by
  have h : Continuous fun x : ℝ => u*x/2 := by fun_prop
  have hl : Continuous fun x : ℝ => Real.log (Real.cosh (u*x/2)) :=
    (Real.continuous_cosh.comp h).log fun _ => (Real.cosh_pos _).ne'
  have hc := (continuous_wilson_cfc (N := N) hl).comp links_continuous
  exact continuous_ofReal.comp (Real.continuous_exp.comp
    ((continuous_re.comp hc.matrix_trace).div_const 2))

private lemma continuous_mirror_links : Continuous (mirrorLinks (N := N)) := by
  refine continuous_pi fun e => ?_
  unfold mirrorLinks
  split_ifs
  · exact (continuous_apply _).inv
  · exact continuous_apply _

private lemma tame_reflected {θ : Grassmann N → Grassmann N} (hθ : IsMirror θ)
    {X : GaugeField (N*2) → Grassmann N} (hX : InPast X) :
    Tame fun U => θ (X (mirrorLinks U)) := by
  intro φ
  let ψ : Grassmann N →ₗ[ℂ] ℂ :=
    { toFun := fun x => conj (φ (θ x))
      map_add' := by intro x y; simp [hθ.add]
      map_smul' := by intro z x; simp [hθ.smul] }
  obtain ⟨h, C, hC⟩ := hX.tame ψ
  refine ⟨?_, C, fun U => ?_⟩
  · simpa [Function.comp_def, ψ] using
      continuous_conj.measurable.comp (h.comp continuous_mirror_links.measurable)
  · simpa [ψ] using hC (mirrorLinks U)

theorem tameIntegrand : TameIntegrand := by
  intro N u m θ hθ X X' hX hX'
  have hg : Tame fun U : GaugeField (N*2) =>
      gaussian (onSpin chargeConj * auxOperator u m (fermionLinks U)) := by
    refine tame_gaussian (M := fun U => onSpin chargeConj * auxOperator u m (fermionLinks U)) ?_
    intro p q
    have h := (continuous_aux_matrix (N := N) u m).matrix_elem p q
    exact ⟨h.measurable, continuous_bounded h⟩
  have hw := continuous_aux_weight (N := N) u
  have ht := (hg.mul ((tame_reflected hθ hX).mul hX'.tame)).map berezin
  exact (ht.smul hw.measurable (continuous_bounded hw)) LinearMap.id


end TargetReconstruction.Step05
