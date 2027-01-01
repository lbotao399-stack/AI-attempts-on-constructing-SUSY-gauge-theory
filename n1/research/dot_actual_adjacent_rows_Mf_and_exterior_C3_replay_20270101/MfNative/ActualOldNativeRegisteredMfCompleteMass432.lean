import ActualOldNativeRegisteredMfLiftMass432
import ActualOrdinaryA0LiteralCenteredExplicitWeightedCover432

/-! Actual original positive pre-sum M_f complete weighted mass,
with true original finite cut lifted label sum bounded by the
complete lifted cover. Exact geometry and literal coefficient
source are preceding modules. Actual recovered native core receipt. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
noncomputable section
set_option maxHeartbeats 1000000
local instance (p:Prop):Decidable p:=Classical.propDecidable p

/-- General summation lemma only; its numerical clients below
use the true actual registered M_f path-mass functions. -/
theorem actualOldNativeRegisteredCoverPositiveSum432(f:LiftVector→ℝ)(η K:ℝ)
    (hη:0<η)(hK:0≤K)(h0:∀z,0≤f z)
    (h:∀z,f z≤K*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))):
    Summable f∧(∑'z,f z)≤K*((1+Real.exp (-η))/(1-Real.exp (-η)))^4:=by
  have hs:Summable (fun z:LiftVector=>K*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))):=
    (actualA0FixedLiftMassSummable432 η hη).mul_left K
  have ht:=Summable.of_nonneg_of_le h0 h hs
  refine ⟨ht,(ht.tsum_le_tsum h hs).trans_eq ?_⟩
  rw [tsum_mul_left]
  exact congrArg (K*·) (actualA0FixedLiftMassExact432 η hη)

theorem actualOldNativeRegisteredBoundedLiftInjective432 (R:ℕ):Function.Injective (boundedLiftVector R):=by
  intro x y h
  funext i
  apply Fin.ext
  have hi:=congrFun h i
  simp only [boundedLiftVector] at hi
  omega

theorem actualOldNativeRegisteredFiniteCoverPositiveSum432(f:LiftVector→ℝ)
    (h0:∀z,0≤f z)(hs:Summable f)(R:ℕ):
    (∑u:Fin 4→Fin (2*R+1),f (boundedLiftVector R u))≤∑'z,f z:=by
  classical
  rw [←Finset.sum_image (fun x _ y _ h=>actualOldNativeRegisteredBoundedLiftInjective432 R h)]
  exact hs.sum_le_tsum _ (fun z _=>h0 z)

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (S:ActualDiagonalPoleSplit)(row:ActualOrdinaryRowConstants)(Ubar:Config N.val)(R:ℕ)
variable (η K:ℝ)(hη:0<η)(hK:0≤K)
local notation "Fibre"=>HistDoubledTwo×Fin 3
variable (hCoef:∀(x:Site N.val)(z:LiftVector)(a b:HistDoubledTwo),
  |actualPhysicalFourierCoefficient (restrictActualRealMomentum
    (actualOrdinaryMfCell S step row (actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)))) z a b|≤
      K/(step.L:ℝ)^2*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ)))

theorem actualOldNativeRegisteredMfRowMassNonneg432(x:Site N.val)(a:Fibre)(z:LiftVector):0≤(actualOldNativeRegisteredMfRowLiftMass432 (M:=M) step S row Ubar R η x · a) z:=by
  unfold actualOldNativeRegisteredMfRowLiftMass432 actualOldNativeRegisteredMfPathWeightedAbs432
  exact Finset.sum_nonneg fun v _=>mul_nonneg (abs_nonneg _) (Real.exp_pos _).le

theorem actualOldNativeRegisteredMfColMassNonneg432(y:Site M.val)(b:Fibre)(z:LiftVector):0≤(actualOldNativeRegisteredMfColLiftMass432 step S row Ubar R η y · b) z:=by
  unfold actualOldNativeRegisteredMfColLiftMass432 actualOldNativeRegisteredMfPathWeightedAbs432
  exact Finset.sum_nonneg fun v _=>mul_nonneg (abs_nonneg _) (Real.exp_pos _).le

theorem actualOldNativeRegisteredMfHitMassNonneg432(q:Link N.val)(z:LiftVector):0≤(actualOldNativeRegisteredMfHitLiftMass432 step S row Ubar R η q) z:=by
  unfold actualOldNativeRegisteredMfHitLiftMass432 actualOldNativeRegisteredMfPathWeightedAbs432
  exact Finset.sum_nonneg fun v _=>mul_nonneg (abs_nonneg _) (Real.exp_pos _).le

include hNM hη hK hCoef

theorem actualOldNativeRegisteredMfWeightedRowComplete432(x:Site N.val)(a:Fibre):
    Summable ((actualOldNativeRegisteredMfRowLiftMass432 (M:=M) step S row Ubar R η x · a))∧(∑u:Fin 4→Fin (2*R+1),(actualOldNativeRegisteredMfRowLiftMass432 (M:=M) step S row Ubar R η x · a) (boundedLiftVector R u))≤
      36*K/(step.L:ℝ)^2*Real.exp (2*η)*((1+Real.exp (-(η/2)))/(1-Real.exp (-(η/2))))^4:=by
  have hP:∀z,(actualOldNativeRegisteredMfRowLiftMass432 (M:=M) step S row Ubar R η x · a) z≤(36*K/(step.L:ℝ)^2*Real.exp (2*η))*Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
    intro z
    exact (actualOldNativeRegisteredMfRowLiftPrice432 step hNM S row Ubar R η K hη hK hCoef x z a).trans_eq (by ring)
  obtain ⟨hs,hc⟩:=actualOldNativeRegisteredCoverPositiveSum432 ((actualOldNativeRegisteredMfRowLiftMass432 (M:=M) step S row Ubar R η x · a)) (η/2) _
    (by positivity) (by positivity) (actualOldNativeRegisteredMfRowMassNonneg432 (M:=M) step S row Ubar R η x a) hP
  exact ⟨hs,(actualOldNativeRegisteredFiniteCoverPositiveSum432 ((actualOldNativeRegisteredMfRowLiftMass432 (M:=M) step S row Ubar R η x · a))
    (actualOldNativeRegisteredMfRowMassNonneg432 step S row Ubar R η x a) hs R).trans hc⟩

theorem actualOldNativeRegisteredMfWeightedColComplete432(y:Site M.val)(b:Fibre):
    Summable ((actualOldNativeRegisteredMfColLiftMass432 step S row Ubar R η y · b))∧(∑u:Fin 4→Fin (2*R+1),(actualOldNativeRegisteredMfColLiftMass432 step S row Ubar R η y · b) (boundedLiftVector R u))≤
      36*K*(step.L:ℝ)^2*Real.exp (2*η)*((1+Real.exp (-(η/2)))/(1-Real.exp (-(η/2))))^4:=by
  have hL:(step.L:ℝ)≠0:=by exact_mod_cast Nat.ne_of_gt step.hL
  have hP:∀z,(actualOldNativeRegisteredMfColLiftMass432 step S row Ubar R η y · b) z≤(36*K*(step.L:ℝ)^2*Real.exp (2*η))*Real.exp (-(η/2)*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
    intro z
    exact (actualOldNativeRegisteredMfColLiftPrice432 step hNM S row Ubar R η K hη hK hCoef y z b).trans_eq
      (by field_simp [hL] <;> ring)
  obtain ⟨hs,hc⟩:=actualOldNativeRegisteredCoverPositiveSum432 ((actualOldNativeRegisteredMfColLiftMass432 step S row Ubar R η y · b)) (η/2) _
    (by positivity) (by positivity) (actualOldNativeRegisteredMfColMassNonneg432 step S row Ubar R η y b) hP
  exact ⟨hs,(actualOldNativeRegisteredFiniteCoverPositiveSum432 ((actualOldNativeRegisteredMfColLiftMass432 step S row Ubar R η y · b))
    (actualOldNativeRegisteredMfColMassNonneg432 step S row Ubar R η y b) hs R).trans hc⟩

theorem actualOldNativeRegisteredMfWeightedHitComplete432(q:Link N.val):
    Summable ((actualOldNativeRegisteredMfHitLiftMass432 step S row Ubar R η q))∧(∑u:Fin 4→Fin (2*R+1),(actualOldNativeRegisteredMfHitLiftMass432 step S row Ubar R η q) (boundedLiftVector R u))≤
      1296*K*(step.L:ℝ)^3*Real.exp (2*η)*(4+4/η)*((1+Real.exp (-(η/4)))/(1-Real.exp (-(η/4))))^4:=by
  have hL:(step.L:ℝ)≠0:=by exact_mod_cast Nat.ne_of_gt step.hL
  have hP:∀z,(actualOldNativeRegisteredMfHitLiftMass432 step S row Ubar R η q) z≤(1296*K*(step.L:ℝ)^3*Real.exp (2*η)*(4+4/η))*Real.exp (-(η/4)*(actualOrdinaryEllCoverLength432 z:ℝ)):=by
    intro z
    exact (actualOldNativeRegisteredMfHitLiftPrice432 step hNM S row Ubar R η K hη hK hCoef q z).trans_eq
      (by field_simp [hL] <;> ring)
  obtain ⟨hs,hc⟩:=actualOldNativeRegisteredCoverPositiveSum432 ((actualOldNativeRegisteredMfHitLiftMass432 step S row Ubar R η q)) (η/4) _
    (by positivity) (by positivity) (actualOldNativeRegisteredMfHitMassNonneg432 step S row Ubar R η q) hP
  exact ⟨hs,(actualOldNativeRegisteredFiniteCoverPositiveSum432 ((actualOldNativeRegisteredMfHitLiftMass432 step S row Ubar R η q))
    (actualOldNativeRegisteredMfHitMassNonneg432 step S row Ubar R η q) hs R).trans hc⟩

end
end Step17Source.Occupied.Marked

#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredCoverPositiveSum432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredBoundedLiftInjective432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredFiniteCoverPositiveSum432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredMfWeightedRowComplete432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredMfWeightedColComplete432
#print axioms Step17Source.Occupied.Marked.actualOldNativeRegisteredMfWeightedHitComplete432