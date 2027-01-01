import ActualOldRegisteredMfWeightedLiftMass432

/-! Actual original positive pre-sum M_f complete weighted mass,
with true original finite cut lifted label sum bounded by the
complete lifted cover. Exact geometry and literal coefficient
source are preceding modules. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeCanonicalLiftPath851
  XuGap.ActualPhysicalFlatSymbolEntry851
open scoped BigOperators
noncomputable section

/-- General summation lemma only; its numerical clients below
use the true actual registered M_f path-mass functions. -/
theorem actualOldRegisteredCoverPositiveSum432(f:LiftVector→ℝ)(η K:ℝ)
    (hη:0<η)(hK:0≤K)(h0:∀z,0≤f z)
    (h:∀z,f z≤K*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))):
    Summable f∧(∑'z,f z)≤K*((1+Real.exp (-η))/(1-Real.exp (-η)))^4:=by
  have hs:Summable (fun z:LiftVector=>K*Real.exp (-η*(actualOrdinaryEllCoverLength432 z:ℝ))):=
    (actualA0FixedLiftMassSummable432 η hη).mul_left K
  have ht:=Summable.of_nonneg_of_le h0 h hs
  refine ⟨ht,(ht.tsum_le_tsum h hs).trans_eq ?_⟩
  rw [tsum_mul_left]
  exact congrArg (K*·) (actualA0FixedLiftMassExact432 η hη)

theorem actualOldRegisteredFiniteCoverPositiveSum432(f:LiftVector→ℝ)
    (h0:∀z,0≤f z)(hs:Summable f)(R:ℕ):
    (∑u:Fin 4→Fin(2*R+1),f (boundedLiftVector R u))≤∑'z,f z:=by
  classical
  rw [←Finset.sum_image (fun x _ y _ h=>boundedLiftVector_injective R h)]
  exact hs.sum_le_tsum _ (fun z _=>h0 z)

variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (step:ActualOrdinaryHistoryStep)(hNM:N.val=step.L*M.val)
variable (S:ActualDiagonalPoleSplit)(row:ActualOrdinaryRowConstants)(Ubar:Config N.val)(R:ℕ)
variable (η K:ℝ)(hη:0<η)(hK:0≤K)
local notation "Fibre"=>HistDoubledTwo×Fin 3
local notation "r" x=>actualCenteredMidResidue step.L (registeredResidue step.L step.hL x)
local notation "len" z=>(actualOrdinaryEllCoverLength432 z:ℝ)
variable (hCoef:∀(x:Site N.val)(z:LiftVector)(a b:HistDoubledTwo),
  |actualPhysicalFourierCoefficient (restrictActualRealMomentum
    (actualOrdinaryMfCell S step row (r x))) z a b|≤
      K/(step.L:ℝ)^2*Real.exp (-η*len z))
local notation "S4" ε=>((1+Real.exp (-ε))/(1-Real.exp (-ε)))^4
local notation "MR" x a=>(fun z=>actualOldRegisteredMfRowLiftMass432 (M:=M) step S row Ubar R η x z a)
local notation "MC" y b=>(fun z=>actualOldRegisteredMfColLiftMass432 step S row Ubar R η y z b)
local notation "MH" q=>actualOldRegisteredMfHitLiftMass432 step S row Ubar R η q

theorem actualOldRegisteredMfRowMassNonneg432(x:Site N.val)(a:Fibre)(z:LiftVector):0≤MR x a z:=by
  unfold actualOldRegisteredMfRowLiftMass432 actualOldRegisteredMfPathWeightedAbs432
  exact Finset.sum_nonneg fun v _=>mul_nonneg (abs_nonneg _) (Real.exp_pos _).le

theorem actualOldRegisteredMfColMassNonneg432(y:Site M.val)(b:Fibre)(z:LiftVector):0≤MC y b z:=by
  unfold actualOldRegisteredMfColLiftMass432 actualOldRegisteredMfPathWeightedAbs432
  exact Finset.sum_nonneg fun v _=>mul_nonneg (abs_nonneg _) (Real.exp_pos _).le

theorem actualOldRegisteredMfHitMassNonneg432(q:Link N.val)(z:LiftVector):0≤MH q z:=by
  unfold actualOldRegisteredMfHitLiftMass432 actualOldRegisteredMfPathWeightedAbs432
  exact Finset.sum_nonneg fun v _=>mul_nonneg (abs_nonneg _) (Real.exp_pos _).le

include hNM hη hK hCoef

theorem actualOldRegisteredMfWeightedRowComplete432(x:Site N.val)(a:Fibre):
    Summable (MR x a)∧(∑u:Fin 4→Fin(2*R+1),MR x a (boundedLiftVector R u))≤
      36*K/(step.L:ℝ)^2*Real.exp (2*η)*S4 (η/2):=by
  have hP:∀z,MR x a z≤(36*K/(step.L:ℝ)^2*Real.exp (2*η))*Real.exp (-(η/2)*len z):=by
    intro z
    exact (actualOldRegisteredMfRowLiftPrice432 step hNM S row Ubar R η K hη hK hCoef x z a).trans_eq (by ring)
  obtain ⟨hs,hc⟩:=actualOldRegisteredCoverPositiveSum432 (MR x a) (η/2) _
    (by positivity) (by positivity) (actualOldRegisteredMfRowMassNonneg432 step S row Ubar R η x a) hP
  exact ⟨hs,(actualOldRegisteredFiniteCoverPositiveSum432 (MR x a)
    (actualOldRegisteredMfRowMassNonneg432 step S row Ubar R η x a) hs R).trans hc⟩

theorem actualOldRegisteredMfWeightedColComplete432(y:Site M.val)(b:Fibre):
    Summable (MC y b)∧(∑u:Fin 4→Fin(2*R+1),MC y b (boundedLiftVector R u))≤
      36*K*(step.L:ℝ)^2*Real.exp (2*η)*S4 (η/2):=by
  have hL:(step.L:ℝ)≠0:=by exact_mod_cast step.hL.ne'
  have hP:∀z,MC y b z≤(36*K*(step.L:ℝ)^2*Real.exp (2*η))*Real.exp (-(η/2)*len z):=by
    intro z
    exact (actualOldRegisteredMfColLiftPrice432 step hNM S row Ubar R η K hη hK hCoef y z b).trans_eq
      (by field_simp [hL];ring)
  obtain ⟨hs,hc⟩:=actualOldRegisteredCoverPositiveSum432 (MC y b) (η/2) _
    (by positivity) (by positivity) (actualOldRegisteredMfColMassNonneg432 step S row Ubar R η y b) hP
  exact ⟨hs,(actualOldRegisteredFiniteCoverPositiveSum432 (MC y b)
    (actualOldRegisteredMfColMassNonneg432 step S row Ubar R η y b) hs R).trans hc⟩

theorem actualOldRegisteredMfWeightedHitComplete432(q:Link N.val):
    Summable (MH q)∧(∑u:Fin 4→Fin(2*R+1),MH q (boundedLiftVector R u))≤
      1296*K*(step.L:ℝ)^3*Real.exp (2*η)*(4+4/η)*S4 (η/4):=by
  have hL:(step.L:ℝ)≠0:=by exact_mod_cast step.hL.ne'
  have hP:∀z,MH q z≤(1296*K*(step.L:ℝ)^3*Real.exp (2*η)*(4+4/η))*Real.exp (-(η/4)*len z):=by
    intro z
    exact (actualOldRegisteredMfHitLiftPrice432 step hNM S row Ubar R η K hη hK hCoef q z).trans_eq
      (by field_simp [hL];ring)
  obtain ⟨hs,hc⟩:=actualOldRegisteredCoverPositiveSum432 (MH q) (η/4) _
    (by positivity) (by positivity) (actualOldRegisteredMfHitMassNonneg432 step S row Ubar R η q) hP
  exact ⟨hs,(actualOldRegisteredFiniteCoverPositiveSum432 (MH q)
    (actualOldRegisteredMfHitMassNonneg432 step S row Ubar R η q) hs R).trans hc⟩

end
end Step17Source.Occupied.Marked
