import ActualOrderedStationaryFrameTable432
import OriginalActualLocalRepairPathFit851

/-! Actual original all-order frame pair guard from LOCAL proof-only
plaquettes in a concrete same-lift route edit program. No global
curvature, no numerical read substitution, no chosen sigma relaxation.
-/
noncomputable section
namespace XuGap.ActualNativePathEdit948
open ActualNativeSignedRootedPredictor851 ActualNativeSignedPathStokes948

def actualEditSwapOnly432 {p q:List Step}:Edit p q→Prop
  | .swap _ _ _ _=>True
  | .cancel _ _ _=>False
  | .insert _ _ _=>False

def actualChainSwapOnly432 {p q:List Step}:Chain p q→Prop
  | .nil _=>True
  | .cons e t=>actualEditSwapOnly432 e∧actualChainSwapOnly432 t

theorem actualPrependSwapOnly432 (s:Step){p q:List Step}(t:Chain p q)
    (ht:actualChainSwapOnly432 t):actualChainSwapOnly432 (prependChain s t):=by
  induction t with
  | nil=>trivial
  | cons e t ih=>
    have he:actualEditSwapOnly432 (prependEdit s e):=by
      cases e <;> simpa [actualEditSwapOnly432,prependEdit] using ht.1
    exact ⟨he,ih ht.2⟩

theorem actualTransSwapOnly432 {p q r:List Step}(t:Chain p q)(u:Chain q r)
    (ht:actualChainSwapOnly432 t)(hu:actualChainSwapOnly432 u):
    actualChainSwapOnly432 (chainTrans t u):=by
  induction t with
  | nil=>exact hu
  | cons e t ih=>exact ⟨ht.1,ih ht.2⟩

theorem actualBubbleSwapOnly432(s:Step)(a b:List Step):
    actualChainSwapOnly432 (bubble s a b):=by
  induction a with
  | nil=>trivial
  | cons v a ih=>
    simp only [bubble]
    apply actualTransSwapOnly432
    · exact actualPrependSwapOnly432 v _ ih
    · trivial

/-- Exact existing bounded permutation program, strengthened to record
that every edit is a genuine adjacent swap, not arbitrary insertion. -/
theorem actualPermPureChain432 (p q:List Step)(h:p.Perm q):
    ∃t:Chain p q,actualChainSwapOnly432 t∧chainSwaps t≤p.length^2:=by
  induction q generalizing p with
  | nil=>
    have he:p=[]:=List.length_eq_zero_iff.mp (by simpa using h.length_eq)
    subst p
    exact ⟨.nil [],trivial,by simp [chainSwaps]⟩
  | cons s q ih=>
    have hm:s∈p:=h.mem_iff.mpr (by simp)
    obtain ⟨a,b,rfl⟩:=List.append_of_mem hm
    have hq:(a++b).Perm q:=(List.perm_middle.symm.trans h).cons_inv
    obtain ⟨t,ht,hc⟩:=ih (a++b) hq
    refine ⟨chainTrans (bubble s a b) (prependChain s t),
      actualTransSwapOnly432 _ _ (actualBubbleSwapOnly432 _ _ _)
        (actualPrependSwapOnly432 s t ht),?_⟩
    rw [chainTrans_swaps,prependChain_swaps,bubble_swaps]
    calc
      _≤a.length+(a++b).length^2:=Nat.add_le_add_left hc _
      _≤(a++s::b).length^2:=by
        simp only [List.length_append,List.length_cons]
        rw [show a.length+(b.length+1)=a.length+b.length+1 by omega,
          show (a.length+b.length+1)^2=(a.length+b.length)^2+2*(a.length+b.length)+1 by ring]
        omega

/-- Fixed deterministic program from actual path labels, not from U
or the numerical coefficient, selected once from finite path algebra. -/
def actualLocalSameLiftProgram432 (p q:List Step)(h:SameLift p q):
    Chain (p++padding q) (q++padding p):=
  Classical.choose (actualPermPureChain432 _ _ (padding_perm p q h))

theorem actualLocalSameLiftProgramSwap432(p q:List Step)(h:SameLift p q):
    actualChainSwapOnly432 (actualLocalSameLiftProgram432 p q h)∧
      chainSwaps (actualLocalSameLiftProgram432 p q h)≤(p.length+2*q.length)^2:=by
  have hh:=Classical.choose_spec (actualPermPureChain432 _ _ (padding_perm p q h))
  refine ⟨hh.1,hh.2.trans ?_⟩
  apply Nat.pow_le_pow_left
  simp only [List.length_append]
  exact Nat.add_le_add_left (padding_length q) _
  
open ActualFiniteSU2OverlapU01
open ActualLocalRepairPathFit851 ActualNativeCurvatureChord851 ActualU1GaugeAdmissionU01
variable {n:ℕ}[NeZero n]

/-- One literal stored-path comparison using ONLY its fixed actual
proof-only face roster. No curvature test on global lattice. -/
theorem actualLocalSameLiftBound432 (U:Config n)(root:Site n)(p q:List Step)
    (h:SameLift p q)(τ:ℝ)(hτ:0≤τ)
    (hLocal:∀f∈chainFaces root (actualLocalSameLiftProgram432 p q h),
      chord (plaquetteGroup U f.1 f.2.1 f.2.2)≤τ):
    chord (signedTransport U root p*(signedTransport U root q)⁻¹)≤
      2*((p.length+2*q.length:ℕ):ℝ)^2*τ:=by
  have hc:=localChainPrice U root (actualLocalSameLiftProgram432 p q h) τ hLocal
  rw [pad_transport,pad_transport] at hc
  have hs:((chainSwaps (actualLocalSameLiftProgram432 p q h):ℕ):ℝ)≤
      ((p.length+2*q.length:ℕ):ℝ)^2:=by
    exact_mod_cast (actualLocalSameLiftProgramSwap432 p q h).2
  exact hc.trans (by nlinarith only [mul_le_mul_of_nonneg_right hs hτ])

end XuGap.ActualNativePathEdit948

namespace Step17Source.Occupied.HardTwo
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualNativeSignedRootedPredictor851
  XuGap.ActualNativeSignedPathStokes948 XuGap.ActualNativePathEdit948
  XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualLocalRepairPathFit851
  XuGap.ActualNativeCurvatureChord851 XuGap.ActualU1GaugeAdmissionU01
variable {n:ℕ}[NeZero n]{I:Type}[Fintype I]

def actualFramePairFirstRoute432 (lift:I→LiftVector)(σ π:FrameOrder)(x u:I):List Step:=
  actualOrderedLiftRoute σ (lift x)++actualOrderedLiftRoute π (lift u-lift x)

def actualFramePairSecondRoute432(lift:I→LiftVector)(σ:FrameOrder)(u:I):List Step:=
  actualOrderedLiftRoute σ (lift u)

theorem actualFramePairSameLift432(lift:I→LiftVector)(σ π:FrameOrder)(x u:I):
    SameLift (actualFramePairFirstRoute432 lift σ π x u)
      (actualFramePairSecondRoute432 lift σ u):=by
  intro j
  have h:signedNet (actualFramePairFirstRoute432 lift σ π x u) j=
      signedNet (actualFramePairSecondRoute432 lift σ u) j:=by
    simp only [actualFramePairFirstRoute432,actualFramePairSecondRoute432,
      signedNet_append,actualOrderedLiftNet,Pi.sub_apply]
    ring
  unfold signedNet at h
  omega

def actualFramePairProofFaces432 (root:Site n)(lift:I→LiftVector)
    (σ π:FrameOrder)(x u:I):List (FaceLabel n):=
  chainFaces root (actualLocalSameLiftProgram432
    (actualFramePairFirstRoute432 lift σ π x u)
    (actualFramePairSecondRoute432 lift σ u)
    (actualFramePairSameLift432 lift σ π x u))

/-- The literal all-order guard is a consequence of complete actual
local weak face tests. The proof-only face roster is independent of
gauge values and retained separately from numerical path reads. -/
theorem actualFrameAllOrderGuardFromLocalFaces432 (U:Config n)
    (root:Site n)(lift:I→LiftVector)(τ δ:ℝ)(hτ:0≤τ)
    (hLocal:∀σ π x u,∀f∈actualFramePairProofFaces432 root lift σ π x u,
      chord (plaquetteGroup U f.1 f.2.1 f.2.2)≤τ)
    (hδ:∀σ π x u,2*((((actualFramePairFirstRoute432 lift σ π x u).length+
      2*(actualFramePairSecondRoute432 lift σ u).length):ℕ):ℝ)^2*τ<δ):
    actualAllOrderFrameGuard U root lift δ:=by
  intro σ π x u
  have h:=actualLocalSameLiftBound432 U root
    (actualFramePairFirstRoute432 lift σ π x u)
    (actualFramePairSecondRoute432 lift σ u)
    (actualFramePairSameLift432 lift σ π x u) τ hτ (hLocal σ π x u)
  unfold actualFramePairFirstRoute432 actualFramePairSecondRoute432 at h
  rw [signedTransport_append,actualOrderedRouteEndpoint] at h
  exact h.trans_lt (hδ σ π x u)

end Step17Source.Occupied.HardTwo
