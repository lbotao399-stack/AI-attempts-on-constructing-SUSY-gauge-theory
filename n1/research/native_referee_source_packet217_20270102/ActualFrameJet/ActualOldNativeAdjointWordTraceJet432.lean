import ActualOldNativeDirectWordLineJet432
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualU1GaugeAdmissionU01
  XuGap.ActualNativeAdjointPathLipschitz851
open scoped Matrix BigOperators Matrix.Norms.L2Operator
noncomputable section
set_option maxRecDepth 2048
set_option maxHeartbeats 800000
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2
theorem actualOldNativeRealCLMLineJet432
    {X Y:Type}[NormedAddCommGroup X][NormedSpace ℝ X][NormedAddCommGroup Y][NormedSpace ℝ Y]
    (L:X→L[ℝ]Y)(f:ℝ→X)(h:ContDiff ℝ 2 f)(x:ℝ):
    deriv (fun t=>L (f t)) x=L (deriv f x) ∧
    iteratedDeriv 2 (fun t=>L (f t)) x=L (iteratedDeriv 2 f x):=by
  have hd(t:ℝ):deriv (fun t=>L (f t)) t=L (deriv f t):=
    (HasFDerivAt.comp_hasDerivAt t L.hasFDerivAt ((h.differentiable (by norm_num) t).hasDerivAt)).deriv
  constructor
  · exact hd x
  · have hL:iteratedDeriv 2 (fun t=>L (f t))=deriv (deriv (fun t=>L (f t))):=by
      change iteratedDeriv (1+1) _=_
      rw [iteratedDeriv_succ,iteratedDeriv_one]
    have hR:iteratedDeriv 2 f=deriv (deriv f):=by
      change iteratedDeriv (1+1) _=_
      rw [iteratedDeriv_succ,iteratedDeriv_one]
    rw [hL,hR]
    rw [show deriv (fun t=>L (f t))=(fun t=>L (deriv f t)) from funext hd]
    have hdf:ContDiff ℝ 1 (deriv f):=h.deriv'
    exact (HasFDerivAt.comp_hasDerivAt x L.hasFDerivAt ((hdf.differentiable (by norm_num) x).hasDerivAt)).deriv
def actualOldNativeAdjointTraceCLM432:Mat2→L[ℝ]ℂ:=
  (-(1/2):ℝ) • (Complex.ofRealCLM.comp (Complex.reCLM.comp
    (Matrix.traceLinearMap (Fin 2) ℝ ℂ).toContinuousLinearMap))
theorem actualOldNativeAdjointTraceCLMRead432(A:Mat2):
    actualOldNativeAdjointTraceCLM432 A=((((-(1/2):ℝ)*(Matrix.trace A).re):ℝ):ℂ):=by
  simp [actualOldNativeAdjointTraceCLM432,Complex.real_smul]
theorem actualOldNativeAdjointTraceCLMPrice432(A:Mat2):
    ‖actualOldNativeAdjointTraceCLM432 A‖≤‖A‖:=by
  rw [actualOldNativeAdjointTraceCLMRead432]
  rw [Complex.norm_real,Real.norm_eq_abs,abs_mul,show |(-(1/2):ℝ)|=1/2 by norm_num]
  have htrace:‖Matrix.trace A‖≤2*‖A‖:=by
    unfold Matrix.trace
    calc
      _≤∑i:Fin 2,‖A i i‖:=norm_sum_le _ _
      _≤∑i:Fin 2,‖A‖:=Finset.sum_le_sum (fun i _=>matrixEntryL2Bound A i i)
      _=_:=by simp
  have h:= (Complex.abs_re_le_norm (Matrix.trace A)).trans htrace
  linarith
theorem actualOldNativeAdjointWordTraceRebind432(U:SU2)(a b:Fin 3):
    actualOldNativeAdjointBlock432 U a b=
      actualOldNativeAdjointTraceCLM432 (colorBasis a*fundamental U*colorBasis b*star (fundamental U)):=by
  rw [actualOldNativeAdjointTraceCLMRead432]
  rfl
variable {n:ℕ}[NeZero n]
local notation "E" => (Link n × Fin 3 → ℝ)
local notation "Uexp" => (fun (v:E) (e:Link n) => actualFrameExpGroup (fun c=>v (e,c)))
theorem actualOldNativeDirectAdjointWordLineJet432(R B C:ℝ)
    (hB:0<B)(hC:0<C)
    (hFrame:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C)
    (v u:E)(hv:‖v‖≤R)(hu:‖u‖≤1)(x:Site n)(p:List Step)(a b:Fin 3):
    ‖deriv (fun t:ℝ=>actualOldNativeAdjointBlock432 (signedTransport (Uexp (v+t • u)) x p) a b) 0‖≤2*B*(p.length:ℝ) ∧
    ‖iteratedDeriv 2 (fun t:ℝ=>actualOldNativeAdjointBlock432 (signedTransport (Uexp (v+t • u)) x p) a b) 0‖≤
      2*C*(p.length:ℝ)+4*B^2*(p.length:ℝ)^2:=by
  let f:ℝ→Mat2:=fun t=>fundamental (signedTransport (Uexp (v+t • u)) x p)
  let L:Mat2→L[ℝ]Mat2:=(starL' ℝ : Mat2 ≃L[ℝ] Mat2).toContinuousLinearMap
  let g:=fun t=>L (f t)
  let A:ℝ→Mat2:=fun _=>colorBasis a
  let D:ℝ→Mat2:=fun _=>colorBasis b
  let P:=A*f*D*g
  let b₁:=B*(p.length:ℝ)
  let c₁:=C*(p.length:ℝ)+B^2*(p.length:ℝ)^2
  have hb:0≤b₁:=by dsimp [b₁];positivity
  have hc:0≤c₁:=by dsimp [c₁];positivity
  have hline:ContDiff ℝ 2 (fun t:ℝ=>v+t • u):=by fun_prop
  have hf:ContDiff ℝ 2 f:=((actualOldNativeDirectSignedWordExpOpSmooth432 x p).of_le (by simp)).comp hline
  have hg:ContDiff ℝ 2 g:=L.contDiff.comp hf
  have hn:‖f 0‖≤1:=by simp [f,fund_norm_one]
  have hgn:‖g 0‖≤1:=by
    change ‖star (f 0)‖≤1
    rwa [norm_star]
  have hfd:=actualOldNativeDirectWordLineJet432 R B C hB hC hFrame v u hv hu x p
  have hgD:=actualOldNativeRealCLMLineJet432 L f hf 0
  have hgd:‖deriv g 0‖≤b₁:=by
    rw [show deriv g 0=L (deriv f 0) from hgD.1]
    change ‖star (deriv f 0)‖≤b₁
    rw [norm_star]
    exact hfd.1
  have hgdd:‖iteratedDeriv 2 g 0‖≤c₁:=by
    rw [show iteratedDeriv 2 g 0=L (iteratedDeriv 2 f 0) from hgD.2]
    change ‖star (iteratedDeriv 2 f 0)‖≤c₁
    rw [norm_star]
    exact hfd.2
  have hA:ContDiff ℝ 2 A:=contDiff_const
  have hD:ContDiff ℝ 2 D:=contDiff_const
  have hAn:‖A 0‖≤1:=by dsimp [A];rw [physicalColorBasisNorm]
  have hDn:‖D 0‖≤1:=by dsimp [D];rw [physicalColorBasisNorm]
  have hAd:‖deriv A 0‖≤0:=by simp [A]
  have hAdd:‖iteratedDeriv 2 A 0‖≤0:=by simp [A,iteratedDeriv_const]
  have hDd:‖deriv D 0‖≤0:=by simp [D]
  have hDdd:‖iteratedDeriv 2 D 0‖≤0:=by simp [D,iteratedDeriv_const]
  have hP1:=actualNativeNormProductJetCap432 hA.contDiffAt hf.contDiffAt hAn hn
    (by norm_num : (0:ℝ)≤0) hb (by norm_num : (0:ℝ)≤0) hc hAd hfd.1 hAdd hfd.2
  have hP1d:‖deriv (A*f) 0‖≤b₁:=by simpa using hP1.2.1
  have hP1dd:‖iteratedDeriv 2 (A*f) 0‖≤c₁:=by simpa using hP1.2.2
  have hP1s:ContDiff ℝ 2 (A*f):=hA.mul hf
  have hP2:=actualNativeNormProductJetCap432 hP1s.contDiffAt hD.contDiffAt hP1.1 hDn
    hb (by norm_num : (0:ℝ)≤0) hc (by norm_num : (0:ℝ)≤0) hP1d hDd hP1dd hDdd
  have hP2d:‖deriv (A*f*D) 0‖≤b₁:=by simpa using hP2.2.1
  have hP2dd:‖iteratedDeriv 2 (A*f*D) 0‖≤c₁:=by simpa using hP2.2.2
  have hP2s:ContDiff ℝ 2 (A*f*D):=hP1s.mul hD
  have hP3:=actualNativeNormProductJetCap432 hP2s.contDiffAt hg.contDiffAt hP2.1 hgn
    hb hb hc hc hP2d hgd hP2dd hgdd
  have hTrace:=actualOldNativeRealCLMLineJet432 actualOldNativeAdjointTraceCLM432 P
    (hP2s.mul hg) 0
  have hR:(fun t:ℝ=>actualOldNativeAdjointBlock432 (signedTransport (Uexp (v+t • u)) x p) a b)=
    (fun t=>actualOldNativeAdjointTraceCLM432 (P t)):=funext (fun t=>actualOldNativeAdjointWordTraceRebind432 _ a b)
  rw [hR,hTrace.1,hTrace.2]
  constructor
  · exact (actualOldNativeAdjointTraceCLMPrice432 _).trans (hP3.2.1.trans (by dsimp [b₁];ring_nf;exact le_rfl))
  · exact (actualOldNativeAdjointTraceCLMPrice432 _).trans (hP3.2.2.trans (by dsimp [b₁,c₁];ring_nf;exact le_rfl))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectAdjointWordLineJet432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRealCLMLineJet432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAdjointTraceCLMPrice432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAdjointWordTraceRebind432
