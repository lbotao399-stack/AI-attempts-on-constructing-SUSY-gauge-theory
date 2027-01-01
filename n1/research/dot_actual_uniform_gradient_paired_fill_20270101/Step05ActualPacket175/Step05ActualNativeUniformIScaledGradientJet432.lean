import Step05ActualNativeUniformIPairRoleJet432
import Step05ActualNativeWeightedConnectorMeanJet432

/-! Genuine cardinal-normalized actual scaled gradient before I/L.
For each original output (i,c), two endpoint roles, every u and
all 24 orientations form one normalized finite mean. Each role
derivative has the same fixed compact pair cap, hence no |I| price.
The factor 2 is the exact two-role sum, not an omitted multiplicity. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open scoped BigOperators Matrix Matrix.Norms.Operator ContDiff
open Filter Topology
set_option maxHeartbeats 1600000
section
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "Z"=>FrameVec I
local notation "B"=>ActualOldBasedMatrixBank432 I
local notation "X"=>B×Z
local notation "R"=>Bool×I×FrameOrder

def rawTopNativeActualGradientScaled432(az:X):Z:=
  (Fintype.card I:ℝ) • actualOldBasedFrameGradient432 az.1 az.2

def rawTopNativeActualGradientRoleRoster432(i:I)(c:Fin 3)(az:X)(r:R):ℝ:=
  2*(if r.1 then rawTopNativeActualPairGradientRole432 (az.1 i r.2.1 r.2.2) (pairRestrict432 i r.2.1 az.2) (.inl c)
     else rawTopNativeActualPairGradientRole432 (az.1 r.2.1 i r.2.2) (pairRestrict432 r.2.1 i az.2) (.inr c))

def rawTopNativeActualGradientRosterWeight432(r:R):ℝ:=
  (Fintype.card R:ℝ)⁻¹

theorem rawTopNativeActualGradientRosterWeightSum432:
    ∑r:R,rawTopNativeActualGradientRosterWeight432 r=1:=by
  have hC:0<(Fintype.card R:ℝ):=by exact_mod_cast (show 0<Fintype.card R from Fintype.card_pos)
  unfold rawTopNativeActualGradientRosterWeight432
  rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]
  exact mul_inv_cancel₀ hC.ne' 

theorem rawTopNativeActualGradientNormalizedMean432(i:I)(c:Fin 3)(az:X):
    rawTopNativeActualGradientScaled432 az (i,c)=
      ∑r:R,rawTopNativeActualGradientRosterWeight432 r • rawTopNativeActualGradientRoleRoster432 i c az r:=by
  have horder:Fintype.card FrameOrder=24:=by decide
  have hC:0<(Fintype.card I:ℝ):=by exact_mod_cast (show 0<Fintype.card I from Fintype.card_pos)
  unfold rawTopNativeActualGradientScaled432
  simp only [Pi.smul_apply,smul_eq_mul]
  rw [rawTopNativeActualBasedGradientNormalizedRead432]
  unfold rawTopNativeActualGradientRosterWeight432 rawTopNativeActualGradientRoleRoster432
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_bool,horder]
  push_cast
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,Bool.false_eq_true,if_true,if_false,smul_eq_mul]
  simp_rw [←Finset.mul_sum]
  field_simp [hC.ne']
  <;> ring

theorem rawTopNativeActualGradientRoleRosterSmooth432(i:I)(c:Fin 3)(r:R):
    ContDiff ℝ ⊤ (fun az:X=>rawTopNativeActualGradientRoleRoster432 i c az r):=by
  unfold rawTopNativeActualGradientRoleRoster432
  split
  · let P:=rawTopNativeActualPairAmbientRestrict432 i r.2.1 r.2.2
    let f:=fun q:PairAll432=>rawTopNativeActualPairGradientRole432 q.1 q.2 (.inl c)
    have hf:ContDiff ℝ ⊤ (f∘P):=(rawTopNativeActualPairGradientRoleSmooth432 (.inl c)).comp P.contDiff
    exact contDiff_const.mul hf
  · let P:=rawTopNativeActualPairAmbientRestrict432 r.2.1 i r.2.2
    let f:=fun q:PairAll432=>rawTopNativeActualPairGradientRole432 q.1 q.2 (.inr c)
    have hf:ContDiff ℝ ⊤ (f∘P):=(rawTopNativeActualPairGradientRoleSmooth432 (.inr c)).comp P.contDiff
    exact contDiff_const.mul hf

theorem rawTopNativeActualGradientScaledSmooth432:
    ContDiff ℝ ⊤ (rawTopNativeActualGradientScaled432 (I:=I)):=by
  change ContDiff ℝ ⊤ ((fun _ : X=>(Fintype.card I:ℝ)) • (fun az:X=>actualOldBasedFrameGradient432 az.1 az.2))
  exact contDiff_const.smul actualOldBasedFrameGradientJointSmooth432

theorem rawTopNativeActualGradientScaledUniformI432(K:ℕ):
    ∃r C:ℝ,0<r∧1≤C∧∀(I:Type)[Fintype I][Nonempty I][DecidableEq I],
      ∀az:ActualOldBasedMatrixBank432 I×FrameVec I,‖az-(actualOldBasedFlatBank432 (I:=I),0)‖≤r→
      ∀k:ℕ,k≤K→‖iteratedFDeriv ℝ k (rawTopNativeActualGradientScaled432 (I:=I)) az‖≤2*C:=by
  obtain ⟨r,C,hr,hC,hRole⟩:=rawTopNativeActualPairRoleUniformI432 K
  refine ⟨r,C,hr,hC,?_⟩
  intro I _ _ _ az haz k hk
  apply rawTopNativeFinitePiJetCap432 _ k az (2*C) (by linarith)
    ((rawTopNativeActualGradientScaledSmooth432 (I:=I)).of_le (by simp))
  intro q
  rcases q with ⟨i,c⟩
  have he:(fun az:ActualOldBasedMatrixBank432 I×FrameVec I=>rawTopNativeActualGradientScaled432 az (i,c))=
      (fun az:ActualOldBasedMatrixBank432 I×FrameVec I=>∑t:Bool×I×FrameOrder,rawTopNativeActualGradientRosterWeight432 t • rawTopNativeActualGradientRoleRoster432 i c az t):=by
    funext az;exact rawTopNativeActualGradientNormalizedMean432 i c az
  rw [he]
  apply rawTopNativeWeightedMeanJet432 rawTopNativeActualGradientRosterWeight432
    (fun _=>by unfold rawTopNativeActualGradientRosterWeight432;positivity)
    rawTopNativeActualGradientRosterWeightSum432
    (rawTopNativeActualGradientRoleRoster432 i c) az k (2*C) (by linarith)
  · intro t
    exact (rawTopNativeActualGradientRoleRosterSmooth432 i c t).contDiffAt.of_le (by simp)
  · intro t
    let S:ℝ→L[ℝ]ℝ:=(2:ℝ) • ContinuousLinearMap.id ℝ ℝ
    have hSread(x:ℝ):S x=2*x:=by unfold S;simp [smul_eq_mul]
    have hS:‖S‖≤2:=by
      apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
      intro x
      rw [hSread]
      simp [norm_mul]
    unfold rawTopNativeActualGradientRoleRoster432
    split
    · let f:=fun az:ActualOldBasedMatrixBank432 I×FrameVec I=>rawTopNativeActualPairGradientRole432 (az.1 i t.2.1 t.2.2) (pairRestrict432 i t.2.1 az.2) (.inl c)
      have hf:ContDiffAt ℝ k f az:=(((rawTopNativeActualPairGradientRoleSmooth432 (.inl c)).comp
        (rawTopNativeActualPairAmbientRestrict432 i t.2.1 t.2.2).contDiff).contDiffAt.of_le (by simp))
      have hEq:(fun a:ActualOldBasedMatrixBank432 I×FrameVec I=>2*f a)=S∘f:=by funext a;exact (hSread (f a)).symm
      change ‖iteratedFDeriv ℝ k (fun a:ActualOldBasedMatrixBank432 I×FrameVec I=>2*f a) az‖≤2*C
      rw [hEq]
      exact (S.norm_iteratedFDeriv_comp_left hf (x:=az) (n:=k) le_rfl).trans
        (mul_le_mul hS (hRole I i t.2.1 t.2.2 (.inl c) az haz k hk) (norm_nonneg _) (by norm_num))
    · let f:=fun az:ActualOldBasedMatrixBank432 I×FrameVec I=>rawTopNativeActualPairGradientRole432 (az.1 t.2.1 i t.2.2) (pairRestrict432 t.2.1 i az.2) (.inr c)
      have hf:ContDiffAt ℝ k f az:=(((rawTopNativeActualPairGradientRoleSmooth432 (.inr c)).comp
        (rawTopNativeActualPairAmbientRestrict432 t.2.1 i t.2.2).contDiff).contDiffAt.of_le (by simp))
      have hEq:(fun a:ActualOldBasedMatrixBank432 I×FrameVec I=>2*f a)=S∘f:=by funext a;exact (hSread (f a)).symm
      change ‖iteratedFDeriv ℝ k (fun a:ActualOldBasedMatrixBank432 I×FrameVec I=>2*f a) az‖≤2*C
      rw [hEq]
      exact (S.norm_iteratedFDeriv_comp_left hf (x:=az) (n:=k) le_rfl).trans
        (mul_le_mul hS (hRole I t.2.1 i t.2.2 (.inr c) az haz k hk) (norm_nonneg _) (by norm_num))

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualGradientNormalizedMean432
#print axioms Step17Source.Occupied.Marked.rawTopNativeActualGradientScaledUniformI432
