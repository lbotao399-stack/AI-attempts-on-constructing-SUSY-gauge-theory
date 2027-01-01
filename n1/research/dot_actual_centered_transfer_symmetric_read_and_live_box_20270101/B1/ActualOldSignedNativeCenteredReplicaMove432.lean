import ActualOldSignedNativeAuxiliaryForestMove432
import OriginalActualReplicaPlaquette851

/-! Exact literal centeredReplica under the same old signed
raw field map. Use the actual crossing predicate, including
period-one coarse wrap; never infer crossings merely from
different coarse endpoints. Source-only. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualReplicaParent851
  XuGap.ActualReplicaPlaquette851 XuGap.ActualNativeSignedRootedPredictor851
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
variable (L:ℕ)(hL:0<L)(hNM:N.val=L*M.val)
  (hodd:2*((L-1)/2)=L-1)
  (cutF:Paper.Lattice N)(cutC:Paper.Lattice M)(h:ActualFirstSignedChannel432)
local notation "A"=>actualOldSignedNativeOrientedStart432 cutF h
local notation "B"=>actualOldSignedNativeOrientedStart432 cutC h
local notation "c"=>(((L-1)/2:ℕ):ℤ)

theorem actualOldNativeCrossesOffset432(x:Site N.val)(i:Fin 4):
    crosses L x i↔actualOldNativeCenteredOffset432 L x i=c:=by
  let a:ℕ:=(coord x i).val+(L-1)/2
  have hr:=Nat.mod_lt a hL
  have hq:=Nat.mod_add_div a L
  unfold crosses actualOldNativeCenteredOffset432
  change L∣a+1↔((a%L:ℕ):ℤ)-c=c
  constructor
  · intro hd
    have hz:(a+1)%L=0:=Nat.mod_eq_zero_of_dvd hd
    have hm: (a%L+1)%L=0:=by simpa [Nat.add_mod] using hz
    have hv:a%L+1=L:=by
      by_contra hne
      have hlt:a%L+1<L:=by omega
      rw [Nat.mod_eq_of_lt hlt] at hm
      omega
    omega
  · intro he
    have hv:a%L+1=L:=by omega
    apply Nat.dvd_of_mod_eq_zero
    rw [Nat.add_mod a 1 L]
    simpa [Nat.add_mod_mod,←Nat.add_mod a 1 L,hv] using
      (Nat.mod_self L)

theorem actualOldNativeCrossesNextOffset432(x:Site N.val)(i:Fin 4):
    crosses L x i↔actualOldNativeCenteredOffset432 L (advance x i) i= -c:=by
  unfold crosses actualOldNativeCenteredOffset432
  rw [coordAdvance,if_pos rfl]
  have he:((coord x i+1).val+(L-1)/2)%L=
      ((coord x i).val+(L-1)/2+1)%L:=by
    rw [show (coord x i+1).val=((coord x i).val+1)%N.val from rfl,hNM]
    simp [Nat.add_mod, Nat.mod_mod_of_dvd _ (dvd_mul_right L M.val),Nat.add_comm ((L-1)/2),Nat.add_assoc]
  rw [he]
  constructor
  · intro hd
    rw [Nat.mod_eq_zero_of_dvd hd]
    omega
  · intro he
    apply Nat.dvd_of_mod_eq_zero
    omega

theorem actualOldSignedReplicaCrossPos432(x:Site N.val)(i:Fin 4)(hi:h.2 i):
    crosses L (A x) (h.1 i)↔crosses L x i:=by
  rw [actualOldNativeCrossesOffset432 L hL hodd,actualOldNativeCrossesOffset432 L hL hodd,
    actualOldSignedTreeOffset432 L hL hNM hodd cutF cutC h]
  simp [actualStationaryHLift,hi]

theorem actualOldSignedReplicaCrossNeg432(x:Site N.val)(i:Fin 4)(hi:¬h.2 i):
    crosses L (retreat (A x) (h.1 i)) (h.1 i)↔crosses L x i:=by
  have he:A (advance x i)=retreat (A x) (h.1 i):=by
    simpa [stepEnd,actualOldSignedPhysicalStep432,hi] using
      actualOldSignedNativeStepEnd432 cutF h x (.inl i)
  rw [←he,actualOldNativeCrossesOffset432 L hL hodd,
    actualOldNativeCrossesNextOffset432 L hL hNM hodd,
    actualOldSignedTreeOffset432 L hL hNM hodd cutF cutC h]
  simp [actualStationaryHLift,hi]
  omega

theorem actualOldSignedNativeCenteredReplica432(U:Config M.val):
    actualOldOrdinarySignedNativeField432 N cutF (centeredReplica L U) h=
      centeredReplica L (actualOldOrdinarySignedNativeField432 M cutC U h):=by
  funext e
  rcases e with ⟨x,i⟩
  rw [actualOldNativeSignedStoredValue432,actualOldSignedNativePositiveStored432]
  by_cases hi:h.2 i
  · simp only [hi,if_true,centeredReplica]
    rw [actualOldSignedReplicaCrossPos432 L hL hNM hodd cutF cutC h x i hi]
    by_cases hc:crosses L x i
    · simp [hc,actualOldSignedTreePhysicalParent432 L hL hNM hodd cutF cutC h,
        actualOldNativeSignedStoredValue432,actualOldSignedNativePositiveStored432,hi]
    · simp [hc]
  · simp only [hi,if_false,centeredReplica]
    rw [actualOldSignedReplicaCrossNeg432 L hL hNM hodd cutF cutC h x i hi]
    by_cases hc:crosses L x i
    · have he:A (advance x i)=retreat (A x) (h.1 i):=by
        simpa [stepEnd,actualOldSignedPhysicalStep432,hi] using
          actualOldSignedNativeStepEnd432 cutF h x (.inl i)
      rw [←he,actualOldSignedTreePhysicalParent432 L hL hNM hodd cutF cutC h,
        physicalParentAdvance L hNM x i,if_pos hc]
      have hco:B (advance (physicalParent L x) i)=retreat (B (physicalParent L x)) (h.1 i):=by
        simpa [stepEnd,actualOldSignedPhysicalStep432,hi] using
          actualOldSignedNativeStepEnd432 cutC h (physicalParent L x) (.inl i)
      simp [hc,hco,actualOldNativeSignedStoredValue432,actualOldSignedNativePositiveStored432,hi]
    · simp [hc]

end
end Step17Source.Occupied.Marked
