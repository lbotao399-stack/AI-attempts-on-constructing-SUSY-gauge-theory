import Step05ActualNativeBasedPairDescriptors432
import Step05ActualNativeUniformPathJetFour432
import Step05ActualNativeFinitePiJetCap432

/-! Uniform degree-1..4 derivatives of the literal original full
based matrix bank. Bounds charge the actual 16P total ordered path
length and a fixed Mat2 entry evaluation, no factor in N or M and
no replacement physical frame. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff Topology

def rawTopNativeMat2EntryCLM432(i j:Fin 2):Mat2→L[ℝ]ℂ:=
  LinearMap.toContinuousLinearMap {
    toFun := fun A=>A i j
    map_add' := by intros;rfl
    map_smul' := by intros;rfl }

variable {I:Type}[Fintype I]
variable {n:ℕ}[NeZero n]
local notation "V" => RawTopPhysicalPotential432 n

def rawTopNativeActualBasedBank432(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(A:V):ActualOldBasedMatrixBank432 I:=
  fun x u o i j=>actualFramePairMatrix (rawTopPhysicalRealFrame432 A 1) (actualOrderedFrameTable r lift σ) 0 x u o i j

theorem rawTopNativeActualBasedPairSmooth432(r:Site n)(lift:I→LiftVector)(σ:FrameOrder)(x u:I)(o:FrameOrder):
    ContDiff ℝ 4 (fun A:V=>actualFramePairMatrix (rawTopPhysicalRealFrame432 A 1) (actualOrderedFrameTable r lift σ) 0 x u o):=by
  let ds:=rawTopNativeBasedPairDescriptors432 (actualOrderedFrameTable r lift σ) x u o
  simp_rw [rawTopNativeBasedPairDescriptorRead432 r lift σ x u o,rawTopNativeDescriptorProductMatrix432]
  apply rawTopNativeOrderedFunctionProductContDiffFour432
  intro f hf
  obtain ⟨d,hd,rfl⟩:=List.mem_map.mp hf
  exact (rawTopNativePhysicalDescriptorSmooth432 d).of_le (by simp)

theorem rawTopNativeActualBasedBankSmooth432(r:Site n)(lift:I→LiftVector)(σ:FrameOrder):
    ContDiff ℝ 4 (rawTopNativeActualBasedBank432 r lift σ):=by
  apply contDiff_pi.mpr
  intro x
  apply contDiff_pi.mpr
  intro u
  apply contDiff_pi.mpr
  intro o
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  exact (rawTopNativeMat2EntryCLM432 i j).contDiff.comp (rawTopNativeActualBasedPairSmooth432 r lift σ x u o)

theorem rawTopNativeActualBasedBankUniformJet432:
    ∃D:ℝ,1≤D∧∀(I:Type)[Fintype I],∀(n:ℕ)[NeZero n],∀r:Site n,
      ∀lift:I→LiftVector,∀σ:FrameOrder,∀P:ℕ,(∀i j,|lift i j|≤(P:ℤ))→
      ∀k:ℕ,1≤k→k≤4→
      ‖iteratedFDeriv ℝ k (rawTopNativeActualBasedBank432 r lift σ) 0‖≤(D*(16*P:ℝ))^k:=by
  classical
  obtain ⟨B,hB,hJet⟩:=rawTopNativeUniformPathJetFour432
  let E:=1+∑i:Fin 2,∑j:Fin 2,‖rawTopNativeMat2EntryCLM432 i j‖
  have hE:1≤E:=by
    unfold E
    have hh:0≤∑i:Fin 2,∑j:Fin 2,‖rawTopNativeMat2EntryCLM432 i j‖:=
      Finset.sum_nonneg (fun i _=>Finset.sum_nonneg (fun j _=>norm_nonneg (rawTopNativeMat2EntryCLM432 i j)))
    linarith
  refine ⟨E*B,by nlinarith,?_⟩
  intro I hI n hn r lift σ P hLift k hk1 hk
  let C:ℝ:=(E*B*(16*P:ℝ))^k
  have hCn:0≤C:=by unfold C;positivity
  apply rawTopNativeFinitePiJetCap432 _ k 0 C hCn ((rawTopNativeActualBasedBankSmooth432 r lift σ).of_le (by exact_mod_cast hk))
  intro x
  apply rawTopNativeFinitePiJetCap432 _ k 0 C hCn
    ((contDiff_pi.mp (rawTopNativeActualBasedBankSmooth432 r lift σ) x).of_le (by exact_mod_cast hk))
  intro u
  apply rawTopNativeFinitePiJetCap432 _ k 0 C hCn
    ((contDiff_pi.mp (contDiff_pi.mp (rawTopNativeActualBasedBankSmooth432 r lift σ) x) u).of_le (by exact_mod_cast hk))
  intro o
  apply rawTopNativeFinitePiJetCap432 _ k 0 C hCn
    ((contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp (rawTopNativeActualBasedBankSmooth432 r lift σ) x) u) o).of_le (by exact_mod_cast hk))
  intro i
  apply rawTopNativeFinitePiJetCap432 _ k 0 C hCn
    ((contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp (contDiff_pi.mp (rawTopNativeActualBasedBankSmooth432 r lift σ) x) u) o) i).of_le (by exact_mod_cast hk))
  intro j
  let f:RawTopPhysicalPotential432 n→Mat2:=fun A=>actualFramePairMatrix (rawTopPhysicalRealFrame432 A 1) (actualOrderedFrameTable r lift σ) 0 x u o
  let L:=rawTopNativeMat2EntryCLM432 i j
  change ‖iteratedFDeriv ℝ k (L∘f) 0‖≤C
  have hf:ContDiff ℝ 4 f:=rawTopNativeActualBasedPairSmooth432 r lift σ x u o
  have hh:=L.norm_iteratedFDeriv_comp_left hf.contDiffAt (x:=0) (n:=k) (by exact_mod_cast hk)
  refine hh.trans ?_
  have hL:‖L‖≤E:=by
    have h1:‖rawTopNativeMat2EntryCLM432 i j‖≤∑j:Fin 2,‖rawTopNativeMat2EntryCLM432 i j‖:=
      Finset.single_le_sum (f:=fun j:Fin 2=>‖rawTopNativeMat2EntryCLM432 i j‖) (fun k _=>norm_nonneg (rawTopNativeMat2EntryCLM432 i k)) (Finset.mem_univ j)
    have h2:(∑j:Fin 2,‖rawTopNativeMat2EntryCLM432 i j‖)≤∑i:Fin 2,∑j:Fin 2,‖rawTopNativeMat2EntryCLM432 i j‖:=
      Finset.single_le_sum (f:=fun i:Fin 2=>∑j:Fin 2,‖rawTopNativeMat2EntryCLM432 i j‖) (fun i _=>Finset.sum_nonneg (fun j _=>norm_nonneg (rawTopNativeMat2EntryCLM432 i j))) (Finset.mem_univ i)
    unfold E L
    linarith [h1.trans h2]
  let ds:=rawTopNativeBasedPairDescriptors432 (actualOrderedFrameTable r lift σ) x u o
  have hlen:ds.length≤16*P:=rawTopNativeBasedPairDescriptorCap432 r lift σ P hLift x u o
  have hPath:‖iteratedFDeriv ℝ k f 0‖≤((ds.length:ℝ)*B)^k:=by
    unfold f
    simp_rw [rawTopNativeBasedPairDescriptorRead432 r lift σ x u o]
    exact hJet n ds k hk
  have hLen:((ds.length:ℝ)*B)^k≤(16*P*B)^k:=by
    apply pow_le_pow_left₀ (by positivity)
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hlen) (by linarith)
  have hEk:E≤E^k:=by
    calc E=E^1:=by simp
         _≤E^k:=pow_le_pow_right₀ hE hk1
  calc
    _≤E*((16*P*B)^k):=mul_le_mul hL (hPath.trans hLen) (norm_nonneg _) (by linarith)
    _≤E^k*((16*P*B)^k):=mul_le_mul_of_nonneg_right hEk (by positivity)
    _=C:=by unfold C;rw [←mul_pow];congr 1;ring

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualBasedBankUniformJet432
