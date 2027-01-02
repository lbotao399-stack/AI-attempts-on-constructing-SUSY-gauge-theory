import ActualOldNativeOriginalOneMeshAdjust432

namespace XuGap.ActualRepairRectCuts432
open ActualNativeFaceSelectorBall851 ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851
 ActualReplicaPlaquette851
noncomputable section
variable {n:ℕ}[NeZero n]

/-- Exact finite product of integer intervals of the retained cell. -/
def actualRepairIntegerVertices432(P:Rect):Finset Index:=by
  classical
  exact Finset.univ.image (fun q:(∀ j:Fin 4,↥(Finset.Icc (P.lo j) (P.hi j)))=>fun j=>(q j).val)

theorem actualRepairIntegerVerticesMem432(P:Rect)(x:Index):
    x∈actualRepairIntegerVertices432 P↔integralContains432 P x:=by
  classical
  constructor
  · intro hx
    obtain ⟨q,_,rfl⟩:=Finset.mem_image.mp hx
    intro j
    exact Finset.mem_Icc.mp (q j).property
  · intro hx
    let q:(∀ j:Fin 4,↥(Finset.Icc (P.lo j) (P.hi j))):=fun j=>⟨x j,Finset.mem_Icc.mpr (hx j)⟩
    exact Finset.mem_image.mpr ⟨q,Finset.mem_univ _,rfl⟩

theorem actualRepairIntegerVerticesCard432(P:Rect)(H:ℕ)
    (hw:∀ j,P.hi j-P.lo j≤(4*H:ℤ)):
    (actualRepairIntegerVertices432 P).card≤(4*H+1)^4:=by
  classical
  unfold actualRepairIntegerVertices432
  apply Finset.card_image_le.trans
  rw [Finset.card_univ,Fintype.card_pi]
  simp only [Fintype.card_coe,Int.card_Icc]
  calc
    _≤∏_j:Fin 4,(4*H+1):=Finset.prod_le_prod' (fun j _=>by
      have hh:=hw j
      omega)
    _=(4*H+1)^4:=by simp

def actualRepairIntegerBoundary432(P:Rect):Finset Index:=by
  classical
  exact (actualRepairIntegerVertices432 P).filter (actualBoundaryVertex432 P)

theorem actualRepairIntegerBoundaryMem432(P:Rect)(x:Index):
    x∈actualRepairIntegerBoundary432 P↔actualBoundaryVertex432 P x:=by
  classical
  constructor
  · intro h
    exact (Finset.mem_filter.mp h).2
  · intro h
    obtain ⟨j,b,hb⟩:=h
    exact Finset.mem_filter.mpr ⟨(actualRepairIntegerVerticesMem432 P x).mpr hb.2.1,⟨j,b,hb⟩⟩

/-- Unique integer lift in the actual retained cell (width<n), including
the period seam. The physical projection is the actual stored site. -/
theorem actualRepairMeshPhysicalInj432(P:Rect)
    (hw:∀ j,P.hi j-P.lo j<(n:ℤ))(x y:Index)
    (hx:integralContains432 P x)(hy:integralContains432 P y)
    (h:actualRepairMeshPhysical432 (n:=n) x=actualRepairMeshPhysical432 y):x=y:=by
  funext j
  have hProj:(x j:ZMod n)=(y j:ZMod n):=by
    have hE:=congrArg (fun q:ActualFiniteSU2OverlapU01.Site n=>((coord q j).val:ZMod n)) h
    simpa [actualRepairMeshPhysical432,fromNativeSiteCoord] using hE
  obtain ⟨k,hk⟩:=(ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp hProj
  have hpos:(0:ℤ)<n:=by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n)
  have hhx:=hx j
  have hhy:=hy j
  have hgap:-(n:ℤ)<x j-y j∧x j-y j<(n:ℤ):=by
    have hW:=hw j
    constructor <;> omega
  by_contra hne
  have hk0:k≠0:=by intro h0;rw [h0,mul_zero] at hk;omega
  by_cases hkp:0<k
  · have hK:1≤k:=by omega
    have hN:(n:ℤ)≤(n:ℤ)*k:=by nlinarith [mul_le_mul_of_nonneg_left hK hpos.le]
    linarith
  · have hK:k≤-1:=by omega
    have hN:(n:ℤ)*k≤-(n:ℤ):=by simpa using mul_le_mul_of_nonneg_left hK hpos.le
    linarith

def actualRepairMeshLift432(P:Rect)(x:ActualFiniteSU2OverlapU01.Site n):Index:=by
  classical
  exact if h:∃z,integralContains432 P z∧actualRepairMeshPhysical432 z=x then Classical.choose h else P.lo

theorem actualRepairMeshLiftSpec432(P:Rect)(x:ActualFiniteSU2OverlapU01.Site n)
    (h:∃z,integralContains432 P z∧actualRepairMeshPhysical432 z=x):
    integralContains432 P (actualRepairMeshLift432 P x)∧
      actualRepairMeshPhysical432 (actualRepairMeshLift432 P x)=x:=by
  unfold actualRepairMeshLift432
  rw [dif_pos h]
  exact Classical.choose_spec h

theorem actualRepairMeshLiftPhysical432(P:Rect)(hw:∀ j,P.hi j-P.lo j<(n:ℤ))
    (x:Index)(hx:integralContains432 P x):
    actualRepairMeshLift432 P (actualRepairMeshPhysical432 (n:=n) x)=x:=by
  have h:=actualRepairMeshLiftSpec432 P (actualRepairMeshPhysical432 (n:=n) x) ⟨x,hx,rfl⟩
  exact actualRepairMeshPhysicalInj432 P hw _ _ h.1 hx h.2

#print axioms actualRepairIntegerVerticesCard432
#print axioms actualRepairIntegerBoundaryMem432
#print axioms actualRepairMeshPhysicalInj432
#print axioms actualRepairMeshLiftPhysical432
end
end XuGap.ActualRepairRectCuts432
