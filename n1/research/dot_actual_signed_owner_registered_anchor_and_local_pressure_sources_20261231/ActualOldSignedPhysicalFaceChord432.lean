import ActualOldSignedPhysicalOrientedAnchor432

/-! Exact physical plaquette chord under actual same-field signed
ordinary pullback. Four sign cases retain the true lower corner,
actual conjugation and possible inverse. This is not a replacement
of the original row's oriented initial anchor. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.ActualNativeCurvatureChord851 XuGap.ActualFiniteSU2OverlapU01
open Matrix
open scoped BigOperators Matrix
variable {N:ℕ+}
local notation "H" => ActualFirstSignedChannel432

theorem actualOldSignedMidSiteAtUnit432 (h:H)(center x:Paper.Lattice N)(i:Fin 4):
    actualFirstSignedMidSiteAt432 N h center (x+Paper.unitStep i)=
      actualFirstSignedMidSiteAt432 N h center x+
      (if h.2 i then Paper.unitStep (h.1 i) else -Paper.unitStep (h.1 i)):=by
  unfold actualFirstSignedMidSiteAt432
  rw [show x+Paper.unitStep i-center=(x-center)+Paper.unitStep i by abel,
    actualFirstSignedSiteUnit432]
  abel

theorem actualOldPaperChordInverse432 (u:Paper.SU2):
    chord (sourceLink u⁻¹)=chord (sourceLink u):=by
  have hU:u.val*star u.val=(1:Matrix (Fin 2) (Fin 2) ℂ):=
    Unitary.mul_star_self_of_mem (Paper.unitary_su u)
  have hInv:(u⁻¹).val*u.val=(1:Matrix (Fin 2) (Fin 2) ℂ):=
    congrArg Subtype.val (inv_mul_cancel u)
  have he:(u⁻¹).val=star u.val:=by
    calc
      _=(u⁻¹).val*(u.val*star u.val):=by rw [hU,Matrix.mul_one]
      _=((u⁻¹).val*u.val)*star u.val:=by rw [Matrix.mul_assoc]
      _=_:=by rw [hInv,Matrix.one_mul]
  unfold chord traceReal
  change Real.sqrt (2-(Matrix.trace (u⁻¹).val).re)=Real.sqrt (2-(Matrix.trace u.val).re)
  rw [he]
  simp [Matrix.trace,Matrix.star_apply]

theorem actualOldPaperPlaquetteSwap432 (U:Paper.GaugeField N)(x:Paper.Lattice N)(i j:Fin 4):
    Paper.plaquette U x j i=(Paper.plaquette U x i j)⁻¹:=by
  simp [Paper.plaquette,mul_inv_rev,mul_assoc]

/-- One actual signed face value is conjugate to either the
positive image face or its inverse, with exact lower corner.
No swapped-field or independent branch. -/
theorem actualOldSignedPlaquetteConjugate432 (cut x:Paper.Lattice N)(h:H)
    (U:Paper.GaugeField N)(i j:Fin 4):
    let y:=actualOldSignedPhysicalFaceLower432 cut h x i j
    let P:=Paper.plaquette U y (h.1 i) (h.1 j)
    let P_h:=Paper.plaquette (actualFirstSignedMidPullFieldAt432 N h (cut+1) U) x i j
    ∃w:Paper.SU2,P_h=w*(if h.2 i=h.2 j then P else P⁻¹)*w⁻¹:=by
  let y:=actualOldSignedPhysicalFaceLower432 cut h x i j
  let a:=U (y,h.1 i)
  let b:=U (y+Paper.unitStep (h.1 i),h.1 j)
  let c:=U (y+Paper.unitStep (h.1 j),h.1 i)
  let d:=U (y,h.1 j)
  have hP:Paper.plaquette U y (h.1 i) (h.1 j)=a*b*c⁻¹*d⁻¹:=by
    simp [Paper.plaquette,a,b,c,d,mul_inv_rev,mul_assoc]
  have hbase:actualFirstSignedMidSiteAt432 N h (cut+1) x=
      y+(if h.2 i then 0 else Paper.unitStep (h.1 i))+
        (if h.2 j then 0 else Paper.unitStep (h.1 j)):=by
    unfold y actualOldSignedPhysicalFaceLower432
    abel
  by_cases hi:h.2 i <;> by_cases hj:h.2 j
  · refine ⟨1,?_⟩
    simp only [hi,hj,if_pos rfl,one_mul,inv_one,mul_one,hP]
    unfold Paper.plaquette actualFirstSignedMidPullFieldAt432 actualFirstSignedMidStoredAt432
    simp [actualOldSignedMidSiteAtUnit432,hi,hj,hbase,a,b,c,d,mul_inv_rev,mul_assoc]
  · refine ⟨d⁻¹,?_⟩
    have hj':h.2 j=false:=Bool.eq_false_iff.mpr hj
    simp only [hi,hj',Bool.true_eq_false,if_false,hP]
    unfold Paper.plaquette actualFirstSignedMidPullFieldAt432 actualFirstSignedMidStoredAt432
    simp [actualOldSignedMidSiteAtUnit432,hi,hj',hbase,a,b,c,d,mul_inv_rev,mul_assoc]
    group
  · refine ⟨a⁻¹,?_⟩
    have hi':h.2 i=false:=Bool.eq_false_iff.mpr hi
    simp only [hi',hj,Bool.false_eq_true,if_false,hP]
    unfold Paper.plaquette actualFirstSignedMidPullFieldAt432 actualFirstSignedMidStoredAt432
    simp [actualOldSignedMidSiteAtUnit432,hi',hj,hbase,a,b,c,d,mul_inv_rev,mul_assoc]
    group
  · refine ⟨(a*b)⁻¹,?_⟩
    have hi':h.2 i=false:=Bool.eq_false_iff.mpr hi
    have hj':h.2 j=false:=Bool.eq_false_iff.mpr hj
    simp only [hi',hj',if_pos rfl,hP]
    unfold Paper.plaquette actualFirstSignedMidPullFieldAt432 actualFirstSignedMidStoredAt432
    simp [actualOldSignedMidSiteAtUnit432,hi',hj',hbase,a,b,c,d,mul_inv_rev,mul_assoc]
    group

theorem actualOldSignedPhysicalFaceChord432 (cut x:Paper.Lattice N)(h:H)
    (U:Paper.GaugeField N)(i j:Fin 4):
    chord (sourceLink (Paper.plaquette (actualFirstSignedMidPullFieldAt432 N h (cut+1) U) x i j))=
      chord (sourceLink (Paper.plaquette U (actualOldSignedPhysicalFaceLower432 cut h x i j)
        (h.1 i) (h.1 j))) :=by
  obtain ⟨w,hw⟩:=actualOldSignedPlaquetteConjugate432 cut x h U i j
  rw [hw,actualTopPaperChordConjugate432]
  split <;> simp [actualOldPaperChordInverse432]

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldSignedPhysicalFaceChord432
