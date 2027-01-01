import ActualOldNativeActiveForestZeroRebound432
set_option maxHeartbeats 500000
set_option maxRecDepth 8000

/-! Original old active mask + actual registered flat row action read
identity -> local flat Poincare on the exact typed row bank.
The action argument is instantiated by flat *ᵥ the actual zero-extended vector. Only the genuine measured direct fine and rooted DQ coefficient
identifications remain as row premises; no abstract hFlat,
local lift, face cover, or separate tree-zero assumption. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open Matrix XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualGeneratedSeedGeometry851
  XuGap.ActualGeneratedAffineMask851 XuGap.ActualNativeAdditiveAxialCurl851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualSixPhysicalRows851
open scoped BigOperators Matrix
noncomputable section
variable (N M:ℕ+)(L:ℕ)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed H:Type}[Fintype Seed][DecidableEq H]
local notation "Col"=>ActualOldOrdinaryNativeCol432 N
local notation "RType"=>ActualOldIdentityInputRow432 N M H
variable (sites:Seed→Finset (NativeSite M.val))(r:ℝ)(tree:Link N.val→Bool)
local notation "Win"=>actualOldOrdinaryNativeWindows432 N M L sites r tree
local instance : DecidableEq Col:=Classical.decEq _
variable (hL:0<L)(hNM:N.val=L*M.val)(tag:Site M.val→FrameOrder)
variable (hTree:tree=actualOldPhysicalForestMask432 L hL hNM tag)
include hTree

theorem actualOldNativeSelectedInternalFlatActionPointwise432
    (h0:H)(e:Link N.val)(c:Fin 3)(he:(e,c)∈(Win).active)
    (hParent:physicalParent (m:=M.val) L e.1=physicalParent L (advance e.1 e.2))
    (hPeriod:2*(4*(L-1))+1<N.val)(cd:ℝ)(hcd:0<cd)
    (action:RType→ℝ)(v:Col→ℝ)
    (hFine:∀f∈actualOldNativeLocalRegisteredFaceBank432 (actualOldNativeCenteredRoot432 L hL hNM e.1) (12*(4*(L-1))+1),
      action (h0,.inl (f,0,c))=
      Real.sqrt (1/384:ℝ)*Real.sqrt cd*
        curl (actualOldNativeActiveColorCochain432 N M L sites r tree v c) f.1
          (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1)):
    let R:=12*(4*(L-1))+1
    let F:=actualOldNativeLocalRegisteredFaceBank432 (actualOldNativeCenteredRoot432 L hL hNM e.1) R
    (v (e,c))^2≤(384*((1+2*(4*(L-1):ℕ))*((R:ℝ)^2))^2/cd)*
      ∑j∈actualOldIdentityFinePatchRows432 (M:=M) h0 c F,
        (action j)^2:=by
  let A:=actualOldNativeActiveColorCochain432 N M L sites r tree v c
  have hzero:∀f,actualOldPhysicalForestMask432 L hL hNM tag f=true→A f=0:=by
    intro f hf
    exact actualOldNativeActiveColorCochainTreeZero432 N M L sites r tree v c f (by rw [hTree]; exact hf)
  have h:=actualOldNativeInternalRegisteredFlatPatchSquare432 L hL hNM tag A e cd hcd hzero hParent hPeriod
  dsimp only at h ⊢
  have heq:A e=v (e,c):=actualOldNativeActiveColorCoordinate432 N M L sites r tree v e c he
  rw [heq] at h
  rw [actualOldIdentityFinePatchSum432]
  have hs:∑f∈actualOldNativeLocalRegisteredFaceBank432 (actualOldNativeCenteredRoot432 L hL hNM e.1) (12*(4*(L-1))+1),
      (action (h0,.inl (f,0,c)))^2=
    ∑f∈actualOldNativeLocalRegisteredFaceBank432 (actualOldNativeCenteredRoot432 L hL hNM e.1) (12*(4*(L-1))+1),
      (Real.sqrt (1/384:ℝ)*Real.sqrt cd*curl A f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1))^2:=by
    apply Finset.sum_congr rfl
    intro f hf
    rw [hFine f hf]
  rw [hs]
  exact h

variable {I:Type}[Fintype I][Nonempty I][DecidableEq I]{J:ℕ}
theorem actualOldNativeSelectedCrossingFlatActionPointwise432
    (h0:H)(e:Link N.val)(c:Fin 3)(he:(e,c)∈(Win).active)
    (b:Link M.val)(D:ActualFirstProtectedBondRecord432 N (I:=I) L J)
    (hRootL:D.rootL=actualOldNativeCenteredRoot432 L hL hNM e.1)
    (hRootR:D.rootR=actualOldNativeCenteredRoot432 L hL hNM (advance e.1 e.2))
    (hPeriod:2*(actualOldRecordTreePatchRadius432 D)+1<N.val)
    (cd κ:ℝ)(hcd:0<cd)(hκ:0<κ)(action:RType→ℝ)(v:Col→ℝ)
    (hFine:∀f∈actualOldNativeLocalRegisteredFaceBank432 D.rootL (12*actualOldRecordTreePatchRadius432 D+1),
      action (h0,.inl (f,0,c))=
      Real.sqrt (1/384:ℝ)*Real.sqrt cd*
        curl (actualOldNativeActiveColorCochain432 N M L sites r tree v c) f.1
          (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1))
    (hNoise:action (h0,.inr (b,c))=
      -Real.sqrt (1/384:ℝ)*Real.sqrt κ*
        actualFirstRecordRootedBondLinear432 D (actualOldNativeActiveColorCochain432 N M L sites r tree v c)):
    let R:=12*actualOldRecordTreePatchRadius432 D+1
    let F:=actualOldNativeLocalRegisteredFaceBank432 D.rootL R
    let C:=768*((1+4*(actualFirstRecordPairMax432 D:ℝ)+L+2*(4*(L-1):ℕ))*(R:ℝ)^2)^2/cd
    (v (e,c))^2≤(C+768/κ)*
      ∑j∈actualOldIdentityCrossingPatchRows432 h0 c F b,
        (action j)^2:=by
  let A:=actualOldNativeActiveColorCochain432 N M L sites r tree v c
  have hzero:∀f,actualOldPhysicalForestMask432 L hL hNM tag f=true→A f=0:=by
    intro f hf
    exact actualOldNativeActiveColorCochainTreeZero432 N M L sites r tree v c f (by rw [hTree]; exact hf)
  have h:=actualOldNativeRecordCrossingRegisteredFlatPatchSquare432 L hL hNM tag D A e cd κ hcd hκ hzero hRootL hRootR hPeriod
  dsimp only at h ⊢
  have heq:A e=v (e,c):=actualOldNativeActiveColorCoordinate432 N M L sites r tree v e c he
  rw [heq] at h
  rw [actualOldIdentityCrossingPatchSum432,hNoise,actualOldFlatIdentityNoiseRowWeight432 κ _ hκ.le]
  have hs:∑f∈actualOldNativeLocalRegisteredFaceBank432 D.rootL (12*actualOldRecordTreePatchRadius432 D+1),
      (action (h0,.inl (f,0,c)))^2=
    ∑f∈actualOldNativeLocalRegisteredFaceBank432 D.rootL (12*actualOldRecordTreePatchRadius432 D+1),
      (Real.sqrt (1/384:ℝ)*Real.sqrt cd*curl A f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1))^2:=by
    apply Finset.sum_congr rfl
    intro f hf
    rw [hFine f hf]
  rw [hs]
  unfold actualOldLocalFlatNoiseEnergy432 at h
  let C:ℝ:=768*((1+4*(actualFirstRecordPairMax432 D:ℝ)+L+2*(4*(L-1):ℕ))*((12*actualOldRecordTreePatchRadius432 D+1:ℕ):ℝ)^2)^2/cd
  let s:ℝ:=∑f∈actualOldNativeLocalRegisteredFaceBank432 D.rootL (12*actualOldRecordTreePatchRadius432 D+1),
      (Real.sqrt (1/384:ℝ)*Real.sqrt cd*curl A f.1 (orderedFaceAxis f.2 0) (orderedFaceAxis f.2 1))^2
  let q:ℝ:=(Real.sqrt (κ/384)*actualFirstRecordRootedBondLinear432 D A)^2
  have hC:0≤C:=by dsimp [C]; positivity
  have hs0:0≤s:=Finset.sum_nonneg (fun _ _=>sq_nonneg _)
  have hq0:0≤q:=sq_nonneg _
  change (v (e,c))^2≤C*s+(768/κ)*q at h
  change (v (e,c))^2≤(C+768/κ)*(s+q)
  have hk:0≤(768:ℝ)/κ:=by positivity
  apply h.trans
  rw [mul_add]
  exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hk) hs0)
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hC) hq0)

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedInternalFlatActionPointwise432
#print axioms Step17Source.Occupied.Marked.actualOldNativeSelectedCrossingFlatActionPointwise432
