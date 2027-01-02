import Step05ActualNativeBasedBankSmoothTop432
import Step05ActualNativeBasedBranchUniformJet432
import Step05ActualNativeFixedRootedFrameFactor432
import Step05ActualNativeLocalProdJetCap432

/-! Actual root-normalized based-frame matrix read before period:
the fixed ambient ψ is composed with the literal finite based matrix
bank, then the true two compact exps and preliminary ordered path.
No derivative cost depending on periodic volume. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualFrameCompletedProjector851 XuGap.ActualU1AdjointAlgebraU01
open XuGap.ActualNativeSignedRootedPredictor851 XuGap.ActualNativeCanonicalLiftPath851
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualNativeCurvatureChord851 XuGap.ActualNativeSignedPathStokes948
open scoped Matrix BigOperators Matrix.Norms.L2Operator ContDiff Topology
variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]
local notation "C" => Fin 3→ℝ
local notation "F" => ActualOldBasedMatrixBank432 I
local notation "Z" => FrameVec I

def rawTopNativeFrameMemberCLM432(i:I):Z→L[ℝ]C:=
  LinearMap.toContinuousLinearMap {
    toFun:=fun z c=>z (i,c)
    map_add':=by intros;rfl
    map_smul':=by intros;rfl }
theorem rawTopNativeFrameMemberNorm432(i:I):‖rawTopNativeFrameMemberCLM432 i‖≤1:=by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  rw [one_mul]
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro c
  exact norm_le_pi_norm z (i,c)

theorem rawTopNativeBasedRootedUniformJet432(ψ:F→Z)(h0:ψ actualOldBasedFlatBank432=0)
    (hψ:ContDiffAt ℝ ⊤ ψ actualOldBasedFlatBank432):
    ∃B:ℝ,1≤B∧∀(n:ℕ)[NeZero n],∀r:Site n,∀lift:I→LiftVector,∀σ:FrameOrder,
      ∀P:ℕ,(∀i j,|lift i j|≤(P:ℤ))→∀i0 i:I,
      let f:=fun a:RawTopPhysicalPotential432 n=>rawTopNativeFixedRootedFrameFactor432
        (rawTopNativeFrameMemberCLM432 i0 (ψ (rawTopNativeActualBasedBank432 r lift σ a)),
         rawTopNativeFrameMemberCLM432 i (ψ (rawTopNativeActualBasedBank432 r lift σ a)),
         fundamental (rawTopNativeDescriptorProduct432
           (rawTopNativePathDescriptors432 r (actualOrderedLiftRoute σ (lift i))) a))
      ContDiffAt ℝ ⊤ f 0∧∀ k : ℕ, 1 ≤ k → k ≤ 4 → ‖iteratedFDeriv ℝ k f 0‖≤(B*(1+P:ℝ))^k:=by
  classical
  obtain ⟨A,D,hA,hD,hZjet⟩:=rawTopNativeActualBasedBranchUniformJet432 ψ hψ
  obtain ⟨E,hE,hPathJet⟩:=rawTopNativeUniformPathJetFour432
  obtain ⟨C0,hC0,hPrice⟩:=rawTopNativeFixedRootedFrameFactorPrice432
  let D0:=24*(1+A)*D*16+4*E+1
  have hD0:1≤D0:=by
    unfold D0
    have hh:0≤24*(1+A)*D*16+4*E:=by positivity
    linarith
  refine ⟨C0*D0,by nlinarith,?_⟩
  intro n hn r lift σ P hLift i0 i
  intro f
  let z:=ψ∘rawTopNativeActualBasedBank432 r lift σ
  let z0:=rawTopNativeFrameMemberCLM432 i0∘z
  let zi:=rawTopNativeFrameMemberCLM432 i∘z
  let ds:=rawTopNativePathDescriptors432 r (actualOrderedLiftRoute σ (lift i))
  let W:=fun a:RawTopPhysicalPotential432 n=>fundamental (rawTopNativeDescriptorProduct432 ds a)
  let g:=fun a=>(z0 a,zi a,W a)
  let K:=D0*(1+P:ℝ)
  have hK:1≤K:=by unfold K; nlinarith
  have hz0:z 0=0:=by unfold z;rw [Function.comp_apply,rawTopNativeActualBasedBankFlat432,h0]
  have hz:ContDiffAt ℝ ⊤ z 0:=by
    have h:=hψ
    rw [←rawTopNativeActualBasedBankFlat432 r lift σ] at h
    exact h.comp 0 (rawTopNativeActualBasedBankSmoothTop432 r lift σ).contDiffAt
  have hs0:ContDiffAt ℝ ⊤ z0 0:=(rawTopNativeFrameMemberCLM432 i0).contDiff.contDiffAt.comp _ hz
  have hsi:ContDiffAt ℝ ⊤ zi 0:=(rawTopNativeFrameMemberCLM432 i).contDiff.contDiffAt.comp _ hz
  have hsW:ContDiffAt ℝ ⊤ W 0:=(rawTopNativeActualWordSmoothTop432 ds).contDiffAt
  have hs:ContDiffAt ℝ ⊤ g 0:=hs0.prodMk (hsi.prodMk hsW)
  have hlen:ds.length≤4*P:=by
    unfold ds
    rw [rawTopNativePathDescriptorLength432,actualOldOrderedLiftRouteLenEq432,canonicalRoute_length]
    calc
      _≤∑j:Fin 4,P:=Finset.sum_le_sum (fun j _=>by
        have hh:=hLift i j
        rw [←Int.natCast_natAbs] at hh
        exact_mod_cast hh)
      _=_:=by simp
  have hW0:W 0=1:=by
    unfold W
    rw [rawTopNativeDescriptorProductMatrix432]
    -- Each literal zero stored group factor is the identity.
    induction ds with
    | nil=>rfl
    | cons d ds ih=>
      change rawTopNativePhysicalDescriptorFactor432 d 0*
        rawTopNativeOrderedFunctionProduct432 (ds.map rawTopNativePhysicalDescriptorFactor432) 0=1
      rw [ih]
      unfold rawTopNativePhysicalDescriptorFactor432 rawTopPhysicalRealFrame432
      simp only [Pi.zero_apply,mul_zero,mul_one]
      rw [show (fun a:Fin 3=>(0:ℝ))=(0:Fin 3→ℝ) from rfl,actualOldFrameExpZero432]
      cases d.2 <;> simp <;> exact fund_one
  have hg0:g 0=(0,(0,1)):=by simp [g,z0,zi,hz0,hW0]
  have hZ(k:ℕ)(hk1:1≤k)(hk4:k≤4):‖iteratedFDeriv ℝ k z 0‖≤K^k:=by
    have hfac:(k.factorial:ℝ)≤24:=by exact_mod_cast Nat.factorial_le hk4
    have hC:1≤24*(1+A):=by linarith
    have hCa:(k.factorial:ℝ)*A≤(24*(1+A))^k:=by
      calc
        _≤24*A:=mul_le_mul_of_nonneg_right hfac hA
        _≤24*(1+A):=by linarith
        _≤_:=by simpa using pow_le_pow_right₀ hC hk1
    have hbase:24*(1+A)*(D*(16*P:ℝ))≤K:=by
      have h1:24*(1+A)*D*16≤D0:=by unfold D0;linarith
      have h2:=mul_le_mul_of_nonneg_right h1 (show (0:ℝ)≤P by positivity)
      unfold K
      calc
        _=(24*(1+A)*D*16)*(P:ℝ):=by ring
        _≤D0*(P:ℝ):=h2
        _≤_:=by nlinarith
    refine (hZjet n r lift σ P hLift k hk4).trans ?_
    calc
      _≤(24*(1+A))^k*(D*(16*P:ℝ))^k:=
        mul_le_mul_of_nonneg_right hCa (by positivity)
      _=(24*(1+A)*(D*(16*P:ℝ)))^k:=(mul_pow _ _ _).symm
      _≤K^k:=pow_le_pow_left₀ (by positivity) hbase _
  have hMember(j:I)(k:ℕ)(hk1:1≤k)(hk4:k≤4):
      ‖iteratedFDeriv ℝ k ((rawTopNativeFrameMemberCLM432 j)∘z) 0‖≤K^k:=by
    refine ((rawTopNativeFrameMemberCLM432 j).norm_iteratedFDeriv_comp_left hz (by simp)).trans ?_
    exact (mul_le_mul (rawTopNativeFrameMemberNorm432 j) (hZ k hk1 hk4) (norm_nonneg _) (by norm_num : (0:ℝ)≤1)).trans_eq (one_mul _)
  have hW(k:ℕ)(hk4:k≤4):‖iteratedFDeriv ℝ k W 0‖≤K^k:=by
    refine (hPathJet n ds k hk4).trans ?_
    apply pow_le_pow_left₀ (by positivity)
    have hlen':(ds.length:ℝ)≤4*P:=by exact_mod_cast hlen
    have h1:4*E≤D0:=by
      unfold D0
      have hz:0≤24*(1+A)*D*16:=by positivity
      linarith
    calc
      _≤(4*(P:ℝ))*E:=mul_le_mul_of_nonneg_right hlen' (by linarith [hE])
      _=(4*E)*(P:ℝ):=by ring
      _≤D0*(P:ℝ):=mul_le_mul_of_nonneg_right h1 (by positivity)
      _≤K:=by unfold K; nlinarith
  have hG(k:ℕ)(hk1:1≤k)(hk4:k≤4):‖iteratedFDeriv ℝ k g 0‖≤K^k:=by
    apply rawTopNativeLocalProdJetCap432 z0 (fun a=>(zi a,W a)) 0 k _ (by positivity)
      (hs0.of_le (by simp)) ((hsi.prodMk hsW).of_le (by simp))
    · exact hMember i0 k hk1 hk4
    · exact rawTopNativeLocalProdJetCap432 zi W 0 k _ (by positivity)
        (hsi.of_le (by simp)) (hsW.of_le (by simp)) (hMember i k hk1 hk4) (hW k hk4)
  have hf:f=rawTopNativeFixedRootedFrameFactor432∘g:=rfl
  rw [hf]
  refine ⟨rawTopNativeFixedRootedFrameFactorSmooth432.contDiffAt.comp 0 hs,?_⟩
  intro k hk1 hk4
  exact (hPrice _ g 0 hg0 hs K hK hG k hk1 hk4).trans_eq (by unfold K;ring)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeFrameMemberNorm432
#print axioms Step17Source.Occupied.Marked.rawTopNativeBasedRootedUniformJet432
