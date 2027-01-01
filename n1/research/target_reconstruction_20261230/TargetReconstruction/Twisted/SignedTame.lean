import TargetReconstruction.Statements.AuxiliaryTwistSplit

/-! The gluino integrand is measurable and bounded for every choice of axis signs. -/

namespace TargetReconstruction.Step05
open Matrix Complex Paper
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {N : ℕ+} (s : Fin 4 → Bool)

open YM.CF YM.CF.Lat in
private lemma signed_self (U : GaugeField N) : IsSelfAdjoint (signedHermitian s U) := by
  -- On periodic axes the colour link cancels the sign of the Wilson frame at the seam.
  let cut := TargetReconstruction.seam N
  let V : RLink N (UNI (Fin 3)) := fun e =>
    if s e.2 then adjointHom (U e)
    else if e.1 e.2 = cut e.2 then -adjointHom (U e) else adjointHom (U e)
  let R := MonoidHom.id (UNI (Fin 3))
  have hop_eq (i : Fin 4) : YM.CF.Lat.shift R V cut i = signedHopping s U i := by
    ext ⟨x,a,c⟩ ⟨y,b,d⟩
    change (if x + unitStep i = y then
      (if x i = cut i then (-1 : ℂ) else 1) *
        ((1 : Op SpinIdx) a b * (V (x,i)).val c d) else 0) = _
    have neg (g : UNI (Fin 3)) : (-g).val = -g.val := rfl
    cases h : s i <;> by_cases e : x i = TargetReconstruction.seam N i <;>
      simp [signedHopping, h, hopping, periodicHopping, V, adjointHom, cut, e, neg]
  have eq : (frame R V cut).H = signedHermitian s U := by
    unfold WilsonFrame.H WilsonFrame.H0 WilsonFrame.inc WilsonFrame.lap WilsonFrame.diff
    let T := YM.CF.Lat.shift R V cut
    change spin N (Fin 3) grading * (-1 + ∑ i, (1 - (1/2:ℝ) • (T i + star (T i)) +
      spin N (Fin 3) (gammaOp i) * ((1/2:ℝ) • (T i - star (T i))))) = _
    simp only [T, hop_eq, spin_is]
    rfl
  rw [← eq]
  exact (frame R V cut).selfadjoint

private lemma signed_continuous : Continuous (signedHermitian (N := N) s) := by
  unfold signedHermitian
  refine continuous_const.mul (continuous_const.add (continuous_finsetSum _ fun i _ => ?_))
  have h : Continuous fun U : GaugeField N => signedHopping s U i := by
    unfold signedHopping
    split_ifs
    · exact hopping_continuous _ _
    refine continuous_matrix fun p q => ?_
    simp only [periodicHopping, Matrix.of_apply]
    split_ifs
    · exact continuous_const.mul ((adjoint_continuous.comp (continuous_apply (p.1,i))).matrix_elem _ _)
    · exact continuous_const
  exact (continuous_const.sub ((h.add h.star).const_smul (1/2 : ℝ))).add
    (continuous_const.mul ((h.sub h.star).const_smul (1/2 : ℝ)))

private lemma signed_cfc {f : ℝ → ℝ} (hf : Continuous f) :
    Continuous fun U : GaugeField (N*2) => cfc f (signedHermitian s (fermionLinks U)) := by
  letI : CStarAlgebra (FieldOp N) := YM.CF.opCStarAlgebra
  exact ((signed_continuous (N := N) s).cfc_of_mem_nhdsSet f
    (s := Set.univ) Filter.univ_mem (signed_self s) hf.continuousOn).comp links_continuous

theorem signedTame : SignedTame := by
  intro N u m s
  have h : Continuous fun x : ℝ => u*x/2 := by fun_prop
  have hc := Real.continuous_cosh.comp h
  have ht : Continuous fun x : ℝ => Real.tanh (u*x/2) := by
    simp only [Real.tanh_eq_sinh_div_cosh]
    exact (Real.continuous_sinh.comp h).div hc fun _ => (Real.cosh_pos _).ne'
  have hl : Continuous fun x : ℝ => Real.log (Real.cosh (u*x/2)) :=
    hc.log fun _ => (Real.cosh_pos _).ne'
  have hw : Continuous fun U : GaugeField (N*2) => (signedWeight u s (fermionLinks U) : ℂ) :=
    continuous_ofReal.comp (Real.continuous_exp.comp
      ((continuous_re.comp (signed_cfc (N := N) s hl).matrix_trace).div_const 2))
  let M := fun U : GaugeField (N*2) => onSpin chargeConj * signedOperator u m s (fermionLinks U)
  have hm : Continuous M :=
    continuous_const.mul (continuous_const.add
      ((continuous_const.add (continuous_const.mul (signed_cfc (N := N) s ht))).const_smul (1/2 : ℝ)))
  have hg := tame_gaussian (M := M) fun p q =>
    ⟨(hm.matrix_elem p q).measurable, continuous_bounded (hm.matrix_elem p q)⟩
  exact ((hg.map berezin).smul hw.measurable (continuous_bounded hw)) LinearMap.id

end
end TargetReconstruction.Step05
