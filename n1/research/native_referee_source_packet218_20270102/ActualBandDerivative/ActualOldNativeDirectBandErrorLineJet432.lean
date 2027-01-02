import ActualOldNativeAdjointWordTraceJet432
import ActualOldNativeDirectExpBandCapInactiveCoherent432
import ActualOldNativeBandErrorEntryEnvelope432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualU1GaugeAdmissionU01
open scoped Matrix BigOperators Topology Matrix.Norms.L2Operator
open Filter
noncomputable section
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2
variable {n:ℕ}[NeZero n]
local notation "E" => (Link n × Fin 3 → ℝ)
local notation "Uexp" => (fun (v:E) (e:Link n) => actualFrameExpGroup (fun c=>v (e,c)))
theorem actualOldNativeDirectBandCapLineGerm432(v u:E)(x:Site n)
    (p:ActualOldNativeTwoBandPaths432)(η K:ℝ)(hη:0<η)(hK:0<K)(hv:‖v‖<K*η/36):
    (fun t:ℝ=>actualOldNativeBandCappedDifference432 (Uexp (v+t • u)) x η K p)=ᶠ[𝓝 0]
      (fun t=>actualOldNativeBandColorDifference432 (Uexp (v+t • u)) x p):=by
  have hcont:Continuous (fun t:ℝ=>‖v+t • u‖):=by fun_prop
  have h0:‖v+(0:ℝ) • u‖<K*η/36:=by simpa using hv
  have hlim:=hcont.continuousAt (x:=0)
  filter_upwards [hlim.tendsto.eventually_lt tendsto_const_nhds h0] with t ht
  apply actualOldNativeDirectExpBandCapInactive432 _ _ _ η K hη hK
  intro q
  simpa only [Real.norm_eq_abs] using (norm_le_pi_norm (v+t • u) q).trans ht.le
theorem actualOldNativeDirectBandErrorLineJet432(R B C:ℝ)
    (hB:0<B)(hC:0<C)
    (hFrame:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C)
    (v u:E)(hv:‖v‖≤R)(hu:‖u‖≤1)(x:Site n)(p:ActualOldNativeTwoBandPaths432)
    (η K:ℝ)(hη:0<η)(hK:0<K)(hvCap:‖v‖<K*η/36)(c d:Fin 3):
    ‖deriv (fun t:ℝ=>actualOldNativeBandCappedDifference432 (Uexp (v+t • u)) x η K p c d) 0‖≤
      4*B*((actualOldNativeBandJoinedRoute432 p).length:ℝ) ∧
    ‖iteratedDeriv 2 (fun t:ℝ=>actualOldNativeBandCappedDifference432 (Uexp (v+t • u)) x η K p c d) 0‖≤
      4*C*((actualOldNativeBandJoinedRoute432 p).length:ℝ)+8*B^2*((actualOldNativeBandJoinedRoute432 p).length:ℝ)^2:=by
  let P:=actualOldNativeBandJoinedRoute432 p
  let Q:=actualOldNativeBandComparisonRoute432 p
  let f:=fun t:ℝ=>actualOldNativeAdjointBlock432 (signedTransport (Uexp (v+t • u)) x P) c d
  let g:=fun t:ℝ=>actualOldNativeAdjointBlock432 (signedTransport (Uexp (v+t • u)) x Q) c d
  have hE:(fun t:ℝ=>actualOldNativeBandCappedDifference432 (Uexp (v+t • u)) x η K p c d)=ᶠ[𝓝 0]
    (f-g):=(actualOldNativeDirectBandCapLineGerm432 v u x p η K hη hK hvCap).mono (fun t ht=>by
      exact (congrArg (fun A:ActualColorBlock=>A c d) ht).trans (by rfl))
  have hline:ContDiff ℝ 2 (fun t:ℝ=>v+t • u):=by fun_prop
  have hf:ContDiff ℝ 2 f:=((actualOldNativeDirectAdjointWordExpSmooth432 x P c d).of_le (by simp)).comp hline
  have hg:ContDiff ℝ 2 g:=((actualOldNativeDirectAdjointWordExpSmooth432 x Q c d).of_le (by simp)).comp hline
  have hF:=actualOldNativeDirectAdjointWordLineJet432 R B C hB hC hFrame v u hv hu x P c d
  have hG:=actualOldNativeDirectAdjointWordLineJet432 R B C hB hC hFrame v u hv hu x Q c d
  have hLen:(Q.length:ℝ)≤P.length:=by exact_mod_cast actualOldNativeBandComparisonLength432 p
  rw [show deriv (fun t:ℝ=>actualOldNativeBandCappedDifference432 (Uexp (v+t • u)) x η K p c d) 0=
    deriv (f-g) 0 from hE.deriv_eq,
    hE.iteratedDeriv_eq 2,deriv_sub (hf.differentiable (by norm_num) 0) (hg.differentiable (by norm_num) 0),
    iteratedDeriv_sub hf.contDiffAt hg.contDiffAt]
  change ‖deriv f 0-deriv g 0‖≤4*B*(P.length:ℝ) ∧
    ‖iteratedDeriv 2 f 0-iteratedDeriv 2 g 0‖≤4*C*(P.length:ℝ)+8*B^2*(P.length:ℝ)^2
  have hLen0:0≤(Q.length:ℝ):=by positivity
  have hsq:((Q.length:ℝ)^2)≤(P.length:ℝ)^2:=pow_le_pow_left₀ hLen0 hLen 2
  constructor
  · exact (norm_sub_le _ _).trans ((add_le_add hF.1 hG.1).trans (by nlinarith [mul_le_mul_of_nonneg_left hLen hB.le]))
  · exact (norm_sub_le _ _).trans ((add_le_add hF.2 hG.2).trans (by nlinarith [mul_le_mul_of_nonneg_left hLen hC.le,mul_le_mul_of_nonneg_left hsq (sq_nonneg B)]))
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectBandCapLineGerm432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectBandErrorLineJet432
