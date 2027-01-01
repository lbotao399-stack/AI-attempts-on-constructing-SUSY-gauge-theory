import ActualSelectedWindowPrimitiveMeasurable432

/-! Actual reconstructed original physical link field on fixed
held-window record. No topology on dependently selected tag or
repair records: require their literal held fundamental matrix
entries measurable, then the entire normalized-coordinate
group exponential and frozen switch give the actual link read. -/
namespace Step17Source.Occupied.HardTwo
open XuGap XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualU1GaugeAdmissionU01 Matrix MeasureTheory
open scoped BigOperators Matrix
noncomputable section
variable {Z:Type}[MeasurableSpace Z]

theorem actualFrameExpEntry_measurable432
    (v:Z→Fin 3→ℝ)(hv:∀c,Measurable (fun z=>v z c))(i j:Fin 2):
    Measurable (fun z=>actualFrameExp (v z) i j):=by
  let s:=fun z:Z=>∑c,(v z c)^2
  have hs:Measurable s:=Finset.measurable_sum _ (fun c _=>(hv c).pow 2)
  have hCos:Measurable (fun z=>actualFrameCosSeries (s z)):=by
    unfold actualFrameCosSeries
    apply Measurable.tsum
    intro k
    exact (measurable_const.mul (hs.pow k)).div_const _
  have hSinc:Measurable (fun z=>actualFrameSincSeries (s z)):=by
    unfold actualFrameSincSeries
    apply Measurable.tsum
    intro k
    exact (measurable_const.mul (hs.pow k)).div_const _
  have hLie:Measurable (fun z=>actualFrameLie (v z) i j):=by
    simp only [actualFrameLie,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    apply Finset.measurable_sum
    intro c _
    exact (Complex.measurable_ofReal.comp (hv c)).mul measurable_const
  simp only [actualFrameExp,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul]
  exact ((Complex.measurable_ofReal.comp hCos).mul measurable_const).add
    ((Complex.measurable_ofReal.comp hSinc).mul hLie)

variable {n:ℕ}[NeZero n]{I R:Type}[Fintype I][DecidableEq I][Fintype R]
variable (w:Windows I (Link n×Fin 3))(A:Z→Rows (Link n×Fin 3) R)
variable (hL:∀r x,Measurable (fun z=>(A z).L r x))
variable (hf:∀r,Measurable (fun z=>(A z).f r))
variable (v:Z→I→ℝ)(hv:∀i,Measurable (fun z=>v z i))

theorem actualHeldCoordinate_measurable432 (g:ℝ)(q:Link n×Fin 3):
    Measurable (fun z=>actualHeldCoordinate w (A z) g (v z) q):=by
  by_cases hx:∃i,w.loc i=q
  · simp only [actualHeldCoordinate,dif_pos hx]
    exact (actualWindowMean_measurable432 w A hL hf (Classical.choose hx)).add
      (measurable_const.mul (hv (Classical.choose hx)))
  · simp only [actualHeldCoordinate,dif_neg hx]
    exact measurable_const

theorem actualHeldFundamentalEntry_measurable432
    (g:ℝ)(Ubar UF:Z→Config n)(frozen:Link n→Bool)(e:Link n)(i j:Fin 2)
    (hB:∀e i j,Measurable (fun z=>fundamental (Ubar z e) i j))
    (hF:∀e i j,Measurable (fun z=>fundamental (UF z e) i j)):
    Measurable (fun z=>fundamental
      (actualHeldNativeField w (A z) g (Ubar z) (UF z) frozen (v z) e) i j):=by
  by_cases h:frozen e=true
  · simpa [actualHeldNativeField,h] using hF e i j
  · simp only [actualHeldNativeField,h,if_false,fund_mul,actualFrameExpGroupMatrix,Matrix.mul_apply]
    apply Finset.measurable_sum
    intro k _
    exact (actualFrameExpEntry_measurable432
      (fun z c=>actualHeldCoordinate w (A z) g (v z) (e,c))
      (fun c=>actualHeldCoordinate_measurable432 w A hL hf v hv g (e,c)) i k).mul
      (hB e k j)

end
end Step17Source.Occupied.HardTwo
