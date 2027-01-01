import Step05ActualNativeTwoStageBasedBranchCompactOrder432
import Step05ActualNativeFixedColorComposeOrder432
import Step05ActualNativeLocalProductDerivativeOrder432

/-! Uniform genuine weak rooted-frame model through arbitrary K on
the actual fixed ambient based branch, including the correctly ordered
two-stage physical background. The constants depend on fixed I, ψ,
K but not the native period or U. Path and member bounds use the real
registered preliminary route. No selected raw reentry claimed here. -/
noncomputable section
set_option maxHeartbeats 1600000
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open scoped Matrix.Norms.L2Operator BigOperators ContDiff Topology
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "F"=>ActualOldBasedMatrixBank432 I
local notation "Z"=>FrameVec I
local notation "C"=>Fin 3→ℝ

def rawTopNativeWeakFrameMemberRead432(i:I):Z→L[ℝ]C:=
  LinearMap.toContinuousLinearMap {toFun:=fun z c=>z (i,c),map_add':=by intros;rfl,map_smul':=by intros;rfl}

theorem rawTopNativeWeakFrameMemberNorm432(i:I):‖rawTopNativeWeakFrameMemberRead432 i‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro c
  exact norm_le_pi_norm z (i,c)

variable {n:ℕ}[NeZero n]
local notation "X"=>ActualFrameInput n
local notation "Y"=>X×X

def rawTopNativeWeakRootedModel432(ψ:F→Z)(U:Config n)(x:Site n)(lift:I→LiftVector)(σ:FrameOrder)(i0 i:I)(p:Y):Mat2:=
  let z:=ψ (rawTopNativeTwoStageActualBasedBank432 U x lift σ p)
  rawTopNativeFixedColorFactor432 false (rawTopNativeWeakFrameMemberRead432 i0 z)*
    rawTopNativeFixedColorFactor432 true (rawTopNativeWeakFrameMemberRead432 i z)*
    rawTopNativeTwoStageWordMatrix432 U (rawTopNativePathDescriptors432 x (actualOrderedLiftRoute σ (lift i))) p

theorem rawTopNativeWeakRootedModelCompactOrder432(ψ:F→Z)(h0:ψ actualOldBasedFlatBank432=0)
    (hψ:ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432)(K:ℕ):
    ∃r B:ℝ,0<r∧1≤B∧∀(n:ℕ)[NeZero n],∀(U:Config n)(x:Site n)(lift:I→LiftVector)(σ:FrameOrder)(P:ℕ),
      (∀i j,|lift i j|≤(P:ℤ))→∀i0 i:I,∀p:ActualFrameInput n×ActualFrameInput n,‖p‖≤1→
      ‖rawTopNativeTwoStageActualBasedBank432 U x lift σ p-actualOldBasedFlatBank432‖≤r→
      ContDiffAt ℝ K (rawTopNativeWeakRootedModel432 ψ U x lift σ i0 i) p∧
      ∀k:ℕ,k≤K→‖iteratedFDeriv ℝ k (rawTopNativeWeakRootedModel432 ψ U x lift σ i0 i) p‖≤(B*(1+P:ℝ))^k:=by
  obtain ⟨r,C0,D0,hr,hC0,hD0,hZ⟩:=rawTopNativeTwoStageBasedBranchCompactOrder432 ψ h0 hψ K
  obtain ⟨E,hE,hExp⟩:=rawTopNativeFixedColorComposeOrder432 K
  obtain ⟨W0,hW0,hWord⟩:=rawTopNativeTwoStageWordUniformOrder432 K
  let Bz:ℝ:=K.factorial*C0*(1+48*D0)
  let B0:ℝ:=E*Bz+12*W0
  have hfac:(1:ℝ)≤K.factorial:=by exact_mod_cast Nat.factorial_pos K
  have hBz:1≤Bz:=one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hfac hC0) (by linarith [hD0])
  have hB0:1≤B0:=by unfold B0;linarith [one_le_mul_of_one_le_of_one_le hE hBz]
  refine ⟨r,3*B0,hr,by linarith,?_⟩
  intro n _ U x lift σ P hLift i0 i p hp hclose
  let z:=ψ∘rawTopNativeTwoStageActualBasedBank432 U x lift σ
  let ds:=rawTopNativePathDescriptors432 x (actualOrderedLiftRoute σ (lift i))
  let F0:=rawTopNativeFixedColorFactor432 false∘rawTopNativeWeakFrameMemberRead432 i0∘z
  let F1:=rawTopNativeFixedColorFactor432 true∘rawTopNativeWeakFrameMemberRead432 i∘z
  let W:=rawTopNativeTwoStageWordMatrix432 U ds
  let D:=B0*(1+P:ℝ)
  have hD:1≤D:=one_le_mul_of_one_le_of_one_le hB0 (by linarith [Nat.cast_nonneg (α:=ℝ) P])
  have hz:=hZ n U x lift σ P hLift p hp hclose
  let Dz:=Bz*(1+P:ℝ)
  have hDz:1≤Dz:=one_le_mul_of_one_le_of_one_le hBz (by linarith [Nat.cast_nonneg (α:=ℝ) P])
  have hZJet(k:ℕ)(hk1:1≤k)(hk4:k≤K):‖iteratedFDeriv ℝ k z p‖≤Dz^k:=by
    have hF:(k.factorial:ℝ)≤K.factorial:=by exact_mod_cast Nat.factorial_le hk4
    have hA:1≤(K.factorial:ℝ)*C0:=one_le_mul_of_one_le_of_one_le hfac hC0
    have hA':(k.factorial:ℝ)*C0≤((K.factorial:ℝ)*C0)^k:=
      (mul_le_mul_of_nonneg_right hF (show 0≤C0 by linarith)).trans (by simpa using pow_le_pow_right₀ hA hk1)
    have hBase:((K.factorial:ℝ)*C0)*(D0*(48*P:ℝ))≤Dz:=by
      unfold Dz Bz
      rw [mul_assoc ((K.factorial:ℝ)*C0)]
      apply mul_le_mul_of_nonneg_left
      nlinarith [show 0≤(P:ℝ) by positivity]
      positivity
    calc
      _≤k.factorial*C0*(D0*(48*P:ℝ))^k:=hz.2.2 k hk4
      _≤((K.factorial:ℝ)*C0)^k*(D0*(48*P:ℝ))^k:=mul_le_mul_of_nonneg_right hA' (by positivity)
      _≤Dz^k:=by rw [←mul_pow];exact pow_le_pow_left₀ (by positivity) hBase _
  have hMember(j:I):ContDiffAt ℝ K (rawTopNativeWeakFrameMemberRead432 j∘z) p∧
      ‖rawTopNativeWeakFrameMemberRead432 j (z p)‖≤1∧∀ k : ℕ, 1 ≤ k → k ≤ K → 
      ‖iteratedFDeriv ℝ k (rawTopNativeWeakFrameMemberRead432 j∘z) p‖≤Dz^k:=by
    let L:=rawTopNativeWeakFrameMemberRead432 j
    refine ⟨L.contDiff.contDiffAt.comp _ hz.2.1,?_,?_⟩
    · exact (L.le_opNorm _).trans ((mul_le_of_le_one_left (norm_nonneg _) (rawTopNativeWeakFrameMemberNorm432 j)).trans hz.1)
    · intro k hk hk4
      refine (L.norm_iteratedFDeriv_comp_left hz.2.1 (x:=p) (n:=k) (by exact_mod_cast hk4)).trans ?_
      exact (mul_le_of_le_one_left (norm_nonneg _) (rawTopNativeWeakFrameMemberNorm432 j)).trans (hZJet k hk hk4)
  have h0j:=hMember i0
  have h1j:=hMember i
  have hF0:=hExp (ActualFrameInput n×ActualFrameInput n) (rawTopNativeWeakFrameMemberRead432 i0∘z) p false h0j.2.1 h0j.1 Dz hDz h0j.2.2
  have hF1:=hExp (ActualFrameInput n×ActualFrameInput n) (rawTopNativeWeakFrameMemberRead432 i∘z) p true h1j.2.1 h1j.1 Dz hDz h1j.2.2
  have hED:E*Dz≤D:=by
    unfold Dz D B0
    rw [←mul_assoc]
    apply mul_le_mul_of_nonneg_right (by linarith [show 0≤W0 by linarith]) (by positivity)
  have hlen:ds.length≤4*P:=by
    unfold ds
    rw [rawTopNativePathDescriptorLength432,actualOldOrderedLiftRouteLenEq432,canonicalRoute_length]
    calc
      _≤∑j:Fin 4,P:=Finset.sum_le_sum (fun j _=>by have hh:=hLift i j;rw [←Int.natCast_natAbs] at hh;exact_mod_cast hh)
      _=_:=by simp
  have hWD:((3*ds.length:ℕ):ℝ)*W0≤D:=by
    have hh:((3*ds.length:ℕ):ℝ)≤12*(P:ℝ):=by exact_mod_cast (show 3*ds.length≤12*P by omega)
    have hh':=mul_le_mul_of_nonneg_right hh (show 0≤W0 by linarith)
    apply hh'.trans
    unfold D B0
    have hE0:0≤E*Bz:=by positivity
    have hP0:0≤(P:ℝ):=by positivity
    calc
      12*(P:ℝ)*W0=12*W0*P:=by ring
      _≤12*W0*(1+P):=mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _≤(E*Bz+12*W0)*(1+P):=mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  let fs:List ((ActualFrameInput n×ActualFrameInput n)→Mat2):=[F0,F1,W]
  have hfs:∀f∈fs,ContDiffAt ℝ K f p:=by
    intro f hf
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · exact hF0.1
    · exact hF1.1
    · exact (rawTopNativeTwoStageWordSmooth432 U ds).contDiffAt.of_le (by simp)
  have hJet:∀f∈fs,∀k:ℕ,k≤K→‖iteratedFDeriv ℝ k f p‖≤D^k:=by
    intro f hf k hk
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at hf
    rcases hf with rfl|rfl|rfl
    · exact (hF0.2 k hk).trans (pow_le_pow_left₀ (by positivity) hED _)
    · exact (hF1.2 k hk).trans (pow_le_pow_left₀ (by positivity) hED _)
    · exact (hWord n U ds p hp k hk).trans (by rw [←mul_pow] <;> exact pow_le_pow_left₀ (by positivity) hWD _)
  have he:rawTopNativeWeakRootedModel432 ψ U x lift σ i0 i=rawTopNativeOrderedFunctionProduct432 fs:=by
    funext p
    unfold rawTopNativeWeakRootedModel432 fs F0 F1 W
    simp [z,ds,rawTopNativeOrderedFunctionProduct432,mul_assoc]
  rw [he]
  refine ⟨rawTopNativeOrderedFunctionProductContDiffAtOrder432 K fs p hfs,?_⟩
  intro k hk
  have h:=rawTopNativeOrderedLocalProductDerivativePriceOrder432 K fs p D (by linarith) hfs hJet k hk
  simpa only [fs,List.length_cons,List.length_nil,Nat.reduceAdd,Nat.cast_ofNat,D,mul_assoc] using h

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeWeakRootedModelCompactOrder432
