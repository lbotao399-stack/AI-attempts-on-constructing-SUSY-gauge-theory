import ActualOldNativeDirectSmoothCorrectorCommonJet432
import ActualNativeCommonFieldPullback432
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
  XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualNativeGroupedPathPrice851
  XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeSignedPathStokes948 XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix Matrix.Norms.L2Operator
open Set
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 2200000
local instance : NormedAlgebra ℝ Mat2 := NormedAlgebra.restrictScalars ℝ ℂ Mat2
variable {n:ℕ}[NeZero n]
local notation "E" => (Link n × Fin 3 → ℝ)
local notation "Uexp" => (fun (v:E) (e:Link n) => actualFrameExpGroup (fun c=>v (e,c)))

/-- The original grouped residual multiplies the flat coefficient by
the true canonical transport before subtracting the actual raw block.
Keep all three color entries in this finite matrix product. -/
theorem actualOldNativeDirectCompensatingWordJet432(R B C:ℝ)
    (hB:0<B)(hC:0<C)
    (hFrame:∀(v u:Fin 3→ℝ)(s:Bool),‖v‖≤R→‖u‖≤1→
      ‖deriv (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤B ∧
      ‖iteratedDeriv 2 (fun t:ℝ=>if s then actualFrameExp (v+t • u) else star (actualFrameExp (v+t • u))) 0‖≤C)
    (v u:E)(hv:‖v‖≤R)(hu:‖u‖≤1)(x:Site n)(q:List Step)(M:ActualColorBlock)(c d:Fin 3):
    let f:=fun t:ℝ=>(M*actualOldNativeAdjointBlock432 (signedTransport (Uexp (v+t • u)) x q)) c d
    let b:=∑k:Fin 3,‖M c k‖
    let k:=4*(B+C+B^2)*(1+(q.length:ℝ))^2
    ‖f 0‖≤b ∧ ‖deriv f 0‖≤b*k ∧ ‖iteratedDeriv 2 f 0‖≤b*k:=by
  let g:=fun (i:Fin 3)(t:ℝ)=>M c i*actualOldNativeAdjointBlock432 (signedTransport (Uexp (v+t • u)) x q) i d
  let k:=4*(B+C+B^2)*(1+(q.length:ℝ))^2
  have hg(i:Fin 3):ContDiff ℝ 2 (g i):=by
    apply ContDiff.mul contDiff_const
    exact ((actualOldNativeDirectAdjointWordExpSmooth432 x q i d).of_le le_top).comp
      (contDiff_const.add (contDiff_id.smul contDiff_const))
  change ‖∑i:Fin 3,g i 0‖≤(∑i:Fin 3,‖M c i‖)∧
    ‖deriv (fun t:ℝ=>∑i:Fin 3,g i t) 0‖≤(∑i:Fin 3,‖M c i‖)*k∧
    ‖iteratedDeriv 2 (fun t:ℝ=>∑i:Fin 3,g i t) 0‖≤(∑i:Fin 3,‖M c i‖)*k
  constructor
  · refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro i _
    change ‖M c i*actualOldNativeAdjointBlock432 (signedTransport (Uexp (v+0 • u)) x q) i d‖≤‖M c i‖
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (actualOldNativeCorrectorAdjointEntry432 _ i d)
  constructor
  · rw [(HasDerivAt.fun_sum (u:=Finset.univ) (fun i _=>((hg i).differentiable (by norm_num) 0).hasDerivAt)).deriv,Finset.sum_mul]
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro i _
    simpa only [g,k,iteratedDeriv_one] using
      actualOldNativeDirectAdjointScaledLineJet432 R B C hB hC hFrame v u hv hu x q i d (M c i) 1 (Or.inl rfl)
  · rw [iteratedDeriv_fun_sum (fun i _=>(hg i).contDiffAt),Finset.sum_mul]
    refine (norm_sum_le _ _).trans ?_
    apply Finset.sum_le_sum
    intro i _
    simpa only [g,k] using actualOldNativeDirectAdjointScaledLineJet432 R B C hB hC hFrame v u hv hu x q i d (M c i) 2 (Or.inr rfl)

theorem actualOldNativeDirectCompensatingWordSmooth432(x:Site n)(q:List Step)(M:ActualColorBlock)(c d:Fin 3):
    ContDiff ℝ 2 (fun v:E=>(M*actualOldNativeAdjointBlock432 (signedTransport (Uexp v) x q)) c d):=by
  simp only [Matrix.mul_apply]
  exact ContDiff.sum (fun i _=>contDiff_const.mul ((actualOldNativeDirectAdjointWordExpSmooth432 x q i d).of_le le_top))
#print axioms actualOldNativeDirectCompensatingWordJet432
#print axioms actualOldNativeDirectCompensatingWordSmooth432
end
end Step17Source.Occupied.Marked
