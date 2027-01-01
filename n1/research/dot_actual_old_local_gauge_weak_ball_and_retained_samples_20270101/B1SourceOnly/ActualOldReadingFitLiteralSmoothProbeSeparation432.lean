import ActualOldReadingFitPureRegisteredProbeImage432

/-! Exact existing Classical quotient separates by the literal
Smooth.value evaluations. The radial tensor reconstruction
must supply hEval from the actual complete probe coordinates,
not an arbitrary injectivity condition. -/
noncomputable section
namespace ReadingFit
open LatticeGap WeightTurn

theorem actualOldLabelAllSmoothZero432(v:Label)
    (h:∀Φ:Smooth,Φ.eval v.val=0):v=0:=by
  obtain ⟨P,hP⟩:=exists_raw v
  have hz:P∈classicalZero:=by
    simp only [classicalZero,Submodule.mem_iInf,LinearMap.mem_ker,AlgHom.toLinearMap_apply]
    intro Φ
    have hΦ:=h Φ
    rw [hP] at hΦ
    exact hΦ
  have hQ:classicalZero.mkQ P=0:=by
    rw [←LinearMap.mem_ker,Submodule.ker_mkQ]
    exact hz
  apply Subtype.ext
  exact hP.trans hQ

variable {Probe:Type}(orders:Probe→List ℕ)
variable (component:∀n,∀a l,curvature (orders a)+weight l=n→
  actualOldPureLabelSpace432 n→ₗ[ℂ]ℂ)

/-- The complete physical probes reconstruct every ordinary
smooth value via the actual radial gauge and jet polarization.
This is the typed original separation receipt, not a replacement
free field equation or an arbitrary projected basis. -/
theorem actualOldRegisteredProbeSeparation432
    (hEval:∀n,0<n→∀v:actualOldPureLabelSpace432 n,
      (∀a l e,component n a l e v=0)→
      ∀Φ:Smooth,Φ.eval (v:Label).val=0):
    ∀n,0<n→Function.Injective (actualOldProbeComponentMap432 orders component n):=by
  intro n hn v w heq
  apply sub_eq_zero.mp
  apply Subtype.ext
  have hz:∀a l e,component n a l e (v-w)=0:=by
    intro a l e
    rw [map_sub,sub_eq_zero]
    exact congrFun (congrFun (congrFun heq a) l) e
  exact actualOldLabelAllSmoothZero432 ((v-w:actualOldPureLabelSpace432 n):Label)
    (hEval n hn _ hz)

end ReadingFit
