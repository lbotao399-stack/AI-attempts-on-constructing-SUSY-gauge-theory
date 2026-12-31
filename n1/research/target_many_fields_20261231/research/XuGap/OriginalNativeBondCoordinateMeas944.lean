import XuGap.OriginalNativeBondTagsMass944

namespace XuGap
open MeasureTheory Matrix
open XuGap.ActualFiniteSU2OverlapU01 (SU2 fundamental traceReal Mat2)
noncomputable section

theorem originalNativeBondEntryMeasurable944 (i j:Fin 2):
    Measurable (fun u:SU2=>u.val.val i j):=by
  have h:Continuous (fun u:SU2=>u.val.val):=
    continuous_subtype_val.comp continuous_subtype_val
  exact ((continuous_apply j).comp ((continuous_apply i).comp h)).measurable

theorem originalNativeBondDensityMeasurable944 {α:Type} [MeasurableSpace α]
    (y:ℝ) (q v:α→SU2) (hq:Measurable q) (hv:Measurable v):
    Measurable (fun x=>originalNativeBondDensity944 y (q x) (v x)):=by
  change Measurable (fun x:α=>
    Real.exp (-y*(1-(Matrix.trace ((v x).val.val*(q x).val.valᴴ)).re/2))/originalNativeBondZ944 y)
  have h₁(i j:Fin 2):Measurable (fun x:α=>(q x).val.val i j):=
    (originalNativeBondEntryMeasurable944 i j).comp hq
  have h₂(i j:Fin 2):Measurable (fun x:α=>(v x).val.val i j):=
    (originalNativeBondEntryMeasurable944 i j).comp hv
  have hc(i j:Fin 2):Measurable (fun x:α=>star ((q x).val.val i j)):=
    Complex.continuous_conj.measurable.comp (h₁ i j)
  have hM:Measurable (fun x:α=>Matrix.trace ((v x).val.val*(q x).val.valᴴ)):=by
    simp only [Matrix.trace,Matrix.diag,Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two]
    exact (((h₂ 0 0).mul (hc 0 0)).add ((h₂ 0 1).mul (hc 0 1))).add
      (((h₂ 1 0).mul (hc 1 0)).add ((h₂ 1 1).mul (hc 1 1)))
  have hTr:Measurable (fun x:α=>(Matrix.trace ((v x).val.val*(q x).val.valᴴ)).re):=
    Complex.continuous_re.measurable.comp hM
  exact (Real.measurable_exp.comp (measurable_const.mul (measurable_const.sub (hTr.div_const _)))).div_const _

#print axioms originalNativeBondEntryMeasurable944
#print axioms originalNativeBondDensityMeasurable944
end
end XuGap
