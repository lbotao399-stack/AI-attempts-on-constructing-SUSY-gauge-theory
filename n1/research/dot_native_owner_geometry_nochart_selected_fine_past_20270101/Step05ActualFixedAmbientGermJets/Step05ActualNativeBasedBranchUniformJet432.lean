import Step05ActualNativeBasedBankUniformJet432
import Step05ActualNativeLocalOuterCompositionPrice432
import Step05UnifiedCompactLogExpLocal432

/-! Actual fixed finite based-frame branch derivative budget before
physical period. The ambient branch and original physical equality
are intentionally separate from this quantitative client. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open scoped BigOperators ContDiff Topology
open Filter
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "A" => ActualOldBasedMatrixBank432 I
local notation "Z" => FrameVec I

theorem rawTopNativeActualBasedBankFlat432 {n:ℕ}[NeZero n](r:Site n)(lift:I→LiftVector)(σ:FrameOrder):
    rawTopNativeActualBasedBank432 r lift σ (0:RawTopPhysicalPotential432 n)=actualOldBasedFlatBank432:=by
  have hu:rawTopPhysicalRealFrame432 (0:RawTopPhysicalPotential432 n) 1=(fun _=>1):=by
    funext e
    unfold rawTopPhysicalRealFrame432
    have hz:(fun a:Fin 3=>(1:ℝ)*(0:RawTopPhysicalPotential432 n) e a)=(0:Fin 3→ℝ):=by
      funext a;simp
    rw [hz]
    exact actualOldFrameExpZero432
  funext x u o i j
  unfold rawTopNativeActualBasedBank432 actualOldBasedFlatBank432
  rw [hu]
  have h:=actualFramePairMatrixFlatZero432 (actualOrderedFrameTable r lift σ) (0:ActualFrameInput n) x u o
  simpa only [smul_zero] using congrArg (fun Q:Mat2=>Q i j) h

theorem rawTopNativeActualBasedBranchUniformJet432(ψ:A→Z)
    (hψ:ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432):
    ∃C D:ℝ,0≤C∧1≤D∧∀(n:ℕ)[NeZero n],∀r:Site n,∀lift:I→LiftVector,∀σ:FrameOrder,∀P:ℕ,
      (∀i j,|lift i j|≤(P:ℤ))→∀k:ℕ,k≤4→
      ‖iteratedFDeriv ℝ k (ψ∘rawTopNativeActualBasedBank432 r lift σ) 0‖≤
        k.factorial*C*(D*(16*P:ℝ))^k:=by
  classical
  obtain ⟨D,hD,hJet⟩:=rawTopNativeActualBasedBankUniformJet432
  let C:=∑j:Fin 5,‖iteratedFDeriv ℝ j.val ψ actualOldBasedFlatBank432‖
  have hC:0≤C:=Finset.sum_nonneg (fun _ _=>norm_nonneg _)
  refine ⟨C,D,hC,hD,?_⟩
  intro n hn r lift σ P hLift k hk
  let f:=rawTopNativeActualBasedBank432 r lift σ
  have hf:ContDiff ℝ k f:=(rawTopNativeActualBasedBankSmooth432 r lift σ).of_le (by exact_mod_cast hk)
  have h0:f 0=actualOldBasedFlatBank432:=rawTopNativeActualBasedBankFlat432 r lift σ
  have hg:ContDiffAt ℝ k ψ (f 0):=by rw [h0];exact hψ.of_le (by simp)
  have hCb:∀ i : ℕ, i ≤ k → ‖iteratedFDeriv ℝ i ψ (f 0)‖≤C:=by
    intro i hi
    let j:Fin 5:=⟨i,by omega⟩
    rw [h0]
    exact Finset.single_le_sum (f:=fun j:Fin 5=>‖iteratedFDeriv ℝ j.val ψ actualOldBasedFlatBank432‖)
      (fun j _=>norm_nonneg (iteratedFDeriv ℝ j.val ψ actualOldBasedFlatBank432)) (Finset.mem_univ j)
  have hDb:∀ i : ℕ, 1 ≤ i → i ≤ k → ‖iteratedFDeriv ℝ i f 0‖≤(D*(16*P:ℝ))^i:=by
    intro i hi hi'
    exact hJet I n r lift σ P hLift i hi (hi'.trans hk)
  exact rawTopNativeLocalOuterCompositionPrice432 f ψ 0 k hf hg C (D*(16*P:ℝ)) hCb hDb

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualBasedBankFlat432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualBasedBranchUniformJet432
