import ActualFrameFullPairFlatTangent432
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! Actual physical SU2 trace deficit at a true identity curve.
The normalized quadratic is exactly half the squared original
iPauli color tangent, using the actual unitary chord identity.
This is the literal Wilson/noise radial degree2 price, not an
independent energy form or a replacement compact field. -/
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix Topology
open Filter
noncomputable section

theorem actualFirstPhysicalChordRadialQuadratic432(u:ℝ→SU2)(v:Fin 3→ℝ)
    (h0:u 0=1)(hD:∀i j,HasDerivAt (fun t:ℝ=>fundamental (u t) i j) (actualFrameLie v i j) 0):
    Tendsto (fun t:ℝ=>(1-(1/2:ℝ)*traceReal (fundamental (u t)))/t^2) (𝓝[≠] 0)
      (𝓝 ((1/2:ℝ)*∑c:Fin 3,(v c)^2)):=by
  let q:=fun (i j:Fin 2)(t:ℝ)=>t⁻¹ • ((fundamental (u t)-(1:Mat2)) i j)
  have hq(i j:Fin 2):Tendsto (q i j) (𝓝[≠] 0) (𝓝 (actualFrameLie v i j)):=by
    simpa only [q,zero_add,h0,fund_one,Matrix.sub_apply] using (hD i j).tendsto_slope_zero
  have hr(i j:Fin 2):Tendsto (fun t:ℝ=>(q i j t).re^2+(q i j t).im^2) (𝓝[≠] 0)
      (𝓝 ((actualFrameLie v i j).re^2+(actualFrameLie v i j).im^2)):=
    ((Complex.continuous_re.continuousAt.tendsto.comp (hq i j)).pow 2).add
      ((Complex.continuous_im.continuousAt.tendsto.comp (hq i j)).pow 2)
  have hs:Tendsto (fun t:ℝ=>(1/4:ℝ)*∑i:Fin 2,∑j:Fin 2,((q i j t).re^2+(q i j t).im^2)) (𝓝[≠] 0)
      (𝓝 ((1/4:ℝ)*∑i:Fin 2,∑j:Fin 2,((actualFrameLie v i j).re^2+(actualFrameLie v i j).im^2))):=
    tendsto_const_nhds.mul (tendsto_finset_sum _ (fun i _=>tendsto_finset_sum _ (fun j _=>hr i j)))
  have hv:=actualFrameLieFrobenius432 v v
  simp only [←pow_two] at hv
  have he:(1/4:ℝ)*∑i:Fin 2,∑j:Fin 2,((actualFrameLie v i j).re^2+(actualFrameLie v i j).im^2)=
      (1/2:ℝ)*∑c:Fin 3,(v c)^2:=by linarith
  rw [he] at hs
  apply hs.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht0:t≠0:=by simpa using ht
  rw [actualFrameUnitaryChordSquare432]
  have hterm(i j:Fin 2):((q i j t).re^2+(q i j t).im^2)=
      (t^2)⁻¹*(((fundamental (u t)-(1:Mat2)) i j).re^2+((fundamental (u t)-(1:Mat2)) i j).im^2):=by
    dsimp only [q]
    simp only [Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,zero_add]
    rw [←inv_pow]
    ring
  simp_rw [hterm]
  simp only [Fin.sum_univ_two,div_eq_mul_inv]
  ring
end
end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualFirstPhysicalChordRadialQuadratic432
