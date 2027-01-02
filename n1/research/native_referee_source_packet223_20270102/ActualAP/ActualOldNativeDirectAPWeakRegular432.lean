import ActualOldNativeDirectSignedWordExpOpSmooth432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualU1AdjointAlgebraU01
  XuGap.ActualNativeSignedPathStokes948
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
local instance : NormedAlgebra ℝ Mat3 := NormedAlgebra.restrictScalars ℝ ℂ Mat3
theorem actualOldNativeAdjointFrameExpZero432:adMatrix (actualFrameExpGroup (0:Fin 3→ℝ))=1:=by
  have h:=actualFrameExpDisplacement (0:Fin 3→ℝ)
  simp only [Pi.zero_apply,abs_zero,Finset.sum_const_zero] at h
  have hz:actualFrameExp (0:Fin 3→ℝ)=1:=sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm h (norm_nonneg _)))
  have hg:actualFrameExpGroup (0:Fin 3→ℝ)=1:=by
    apply XuGap.ActualSU2HaarU01.mat_injective
    change fundamental (actualFrameExpGroup (0:Fin 3→ℝ))=fundamental (1:SU2)
    rw [actualFrameExpGroupMatrix,hz,fund_one]
  rw [hg,adjoint_one]
theorem actualOldNativeAdjointFrameExpSmooth432:ContDiff ℝ ⊤ (fun u:Fin 3→ℝ=>adMatrix (actualFrameExpGroup u)):=by
  let A:=fun u:Fin 3→ℝ=>adMatrix (actualFrameExpGroup u)
  have h:(fun u=>∑i:Fin 3,∑j:Fin 3,A u i j • Matrix.single i j (1:ℂ))=A:=by
    funext u
    conv_rhs => rw [Matrix.matrix_eq_sum_single (A u)]
    simp only [Matrix.smul_single,smul_eq_mul,mul_one]
  change ContDiff ℝ ⊤ A
  rw [←h]
  apply ContDiff.sum
  intro i _
  apply ContDiff.sum
  intro j _
  have hC:ContDiff ℝ ⊤ (fun u:Fin 3→ℝ=>fun q:Link 1×Fin 3=>u q.2):=by fun_prop
  have hg:ContDiff ℝ ⊤ (fun v:Link 1×Fin 3→ℝ=>actualOldNativeAdjointBlock432
      (signedTransport (fun e=>actualFrameExpGroup (fun c=>v (e,c))) (default:Site 1) [Sum.inl 0]) i j):=
    actualOldNativeDirectAdjointWordExpSmooth432 (n:=1) default [Sum.inl 0] i j
  have he:ContDiff ℝ ⊤ (fun x=>A x i j):=by
    have heq : (fun x=>A x i j) = ((fun v:Link 1×Fin 3→ℝ=>actualOldNativeAdjointBlock432 (signedTransport (fun e=>actualFrameExpGroup (fun c=>v (e,c))) (default:Site 1) [Sum.inl 0]) i j) ∘ (fun u:Fin 3→ℝ=>fun q:Link 1×Fin 3=>u q.2)) := by
      funext x
      simp [A, signedTransport, stepUnit, adMatrix, actualOldNativeAdjointBlock432, Function.comp_apply]
    rw [heq]
    exact hg.comp hC
  exact he.smul contDiff_const
theorem actualOldNativeAdjointFrameExpWeakRadius432:
    ∃R:ℝ,0<R∧∀u:Fin 3→ℝ,‖u‖<R→‖adMatrix (actualFrameExpGroup u)-1‖<1/240:=by
  let f:=fun u:Fin 3→ℝ=>adMatrix (actualFrameExpGroup u)
  have h:ContinuousAt f 0:=actualOldNativeAdjointFrameExpSmooth432.continuous.continuousAt
  obtain ⟨R,hR,h⟩:=Metric.continuousAt_iff.mp (show ContinuousAt f 0 from h) (1/240) (by norm_num)
  refine ⟨R,hR,?_⟩
  intro u hu
  have hh:=h (show dist u (0:Fin 3→ℝ)<R by simpa only [dist_zero_right] using hu)
  simpa only [f,actualOldNativeAdjointFrameExpZero432,dist_eq_norm] using hh
theorem actualOldNativeAdjointOpNormOne432(u:SU2):‖adMatrix u‖=1:=by
  have h:=Matrix.l2_opNorm_conjTranspose_mul_self (adMatrix u)
  change ‖star (adMatrix u)*adMatrix u‖=‖adMatrix u‖*‖adMatrix u‖ at h
  rw [adjoint_unitaryL,norm_one] at h
  nlinarith [norm_nonneg (adMatrix u)]
theorem actualOldNativeAdjointMulDelta432(u v:SU2):
    ‖adMatrix (u*v)-1‖≤‖adMatrix u-1‖+‖adMatrix v-1‖:=by
  rw [adjoint_mul,show adMatrix u*adMatrix v-1=(adMatrix u-1)*adMatrix v+(adMatrix v-1) by noncomm_ring]
  refine (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) le_rfl)
    |>.trans_eq (by rw [actualOldNativeAdjointOpNormOne432,mul_one])
theorem actualOldNativeAdjointInverseDelta432(u:SU2):
    ‖adMatrix u⁻¹-1‖=‖adMatrix u-1‖:=by
  calc
    _=‖star (adMatrix u-1)‖:=by rw [adjoint_inverse,star_sub,star_one]
    _=_:=norm_star _
theorem actualOldNativeDirectAPWeakRegular432:
    ∃R:ℝ,0<R∧∀{n:ℕ}[NeZero n](v:Link n×Fin 3→ℝ),‖v‖<R→
      ∀(x:Site n)(i j:Fin 4),‖adMatrix (plaquetteGroup (fun e=>actualFrameExpGroup (fun c=>v (e,c))) x i j)-1‖≤1/60:=by
  obtain ⟨R,hR,hRall⟩:=actualOldNativeAdjointFrameExpWeakRadius432
  refine ⟨R,hR,?_⟩
  intro n hn v hv x i j
  let U:Config n:=fun e=>actualFrameExpGroup (fun c=>v (e,c))
  have h(e:Link n):‖adMatrix (U e)-1‖<1/240:=by
    apply hRall
    exact ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr (fun c=>norm_le_pi_norm v (e,c))).trans_lt hv
  have h1:=actualOldNativeAdjointMulDelta432 (U (x,i)*U (advance x i,j)*(U (advance x j,i))⁻¹) (U (x,j))⁻¹
  have h2:=actualOldNativeAdjointMulDelta432 (U (x,i)*U (advance x i,j)) (U (advance x j,i))⁻¹
  have h3:=actualOldNativeAdjointMulDelta432 (U (x,i)) (U (advance x i,j))
  rw [actualOldNativeAdjointInverseDelta432] at h1
  rw [actualOldNativeAdjointInverseDelta432] at h2
  change ‖adMatrix (plaquetteGroup U x i j)-1‖≤_
  unfold plaquetteGroup
  linarith [h (x,i),h (advance x i,j),h (advance x j,i),h (x,j)]
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeAdjointFrameExpZero432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAdjointFrameExpSmooth432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAdjointFrameExpWeakRadius432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAdjointOpNormOne432
#print axioms Step17Source.Occupied.Marked.actualOldNativeAdjointMulDelta432
#print axioms Step17Source.Occupied.Marked.actualOldNativeDirectAPWeakRegular432
