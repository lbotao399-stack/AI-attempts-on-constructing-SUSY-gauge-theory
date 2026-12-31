import ChargeLimit.AnomalyCorrelation

/-! Scalar covariance of the centered two-point form, obtained
directly from the target transformation law. -/
noncomputable section
open Paper Filter LineDeriv
open scoped SchwartzMap Topology InnerProductSpace ContDiff
namespace ChargeLimit.Anomaly
open Physical
variable {R : QuantumTheory} {f g : Test} {i j k l : Fin 4}
variable {C : Form}
open Ordered Frames

def spinPull (A : Spin) (f : Test) : Test :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (L A) f

lemma spinPull_eq (A : Spin) (f : Test) (u : X) :
    spinPull A f u = f (L A u) := rfl

lemma spinPull_cont (f : Test) : Continuous fun A => spinPull A f :=
  affine_continuous (fun _ => 0) (fun A => (L A).toContinuousLinearMap)
    (fun A => (L A⁻¹).toContinuousLinearMap) continuous_const L_continuous
    (L_continuous.comp continuous_inv) inverse f _ (by
      intro A x
      rw [sub_zero]
      rfl)

lemma applied_spin (W : IsWightman R) (A : Spin) (f : Test) :
    R.poincare 0 A (applied W (spinPull A f)) = applied W f := by
  let Ω := vacuum (kin W)
  have he := W.covariant 0 A (.bilinear true) (spinPull A f) f Ω Ω
    (fun x => by rw [zero_add]; rfl) (W.vacuum_invariant 0 A)
  rw [Finset.sum_eq_single (.bilinear true)] at he
  · rw [show covariance A (.bilinear true) (.bilinear true) = 1 from rfl,one_smul] at he
    exact he
  · intro m _ h
    have hm : covariance A (.bilinear true) m = 0 := by
      cases m with
      | bilinear b =>
        cases b
        · rfl
        · exact (h rfl).elim
      | strength => rfl
    rw [hm,zero_smul]
  simp

lemma fluctuation_spin (W : IsWightman R) (A : Spin) (f : Test) :
    R.poincare 0 A (fluctuation W (spinPull A f)) = fluctuation W f := by
  rw [fluctuation_apply,map_sub,map_smul,applied_spin,W.vacuum_invariant,fluctuation_apply,
    ← (R.poincare 0 A).inner_map_map R.vacuum (applied W (spinPull A f)),
    W.vacuum_invariant,applied_spin]

lemma corr_spin (W : IsWightman R) (A : Spin) (f g : Test) :
    corr W (spinPull A f) (spinPull A g) = corr W f g := by
  rw [corr_apply,corr_apply,← (R.poincare 0 A).inner_map_map,fluctuation_spin,fluctuation_spin]

end ChargeLimit.Anomaly
