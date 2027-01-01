import ActualHistoryExteriorSignedPhase432

/-! Monomial image of the actual sorted subset and exact signed
cochain intertwiner. Finite exterior degree, no cochain replacement.
Source-only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open scoped BigOperators Matrix

def actualHistFaceImage432 (r:ℕ)(σ:Equiv.Perm (Fin 4)):Equiv.Perm (HistFace r) where
  toFun I:=⟨I.val.map σ.toEmbedding,by simp [I.property]⟩
  invFun I:=⟨I.val.map σ.symm.toEmbedding,by simp [I.property]⟩
  left_inv I:=by
    apply Subtype.ext
    ext i
    simp
  right_inv I:=by
    apply Subtype.ext
    ext i
    simp

theorem actualHistFaceImageVal432 (r:ℕ)(σ:Equiv.Perm (Fin 4))(I:HistFace r):
    (actualHistFaceImage432 r σ I).val=I.val.image σ:=by
  change I.val.map σ.toEmbedding = I.val.image σ
  exact Finset.map_eq_image _ _

theorem actualHistCohomologicalActionEntry432 (r:ℕ)(σ:HistSignedCoord)(p:HistMomentum)
    (I J:HistFace r):
    histCohomologicalAction r σ p J I=
      if J=actualHistFaceImage432 r σ.1 I then histFaceSignedPhase σ p I.val else 0:=by
  unfold histCohomologicalAction
  rw [←actualHistFaceImageVal432]
  by_cases h:J=actualHistFaceImage432 r σ.1 I
  · simp [h]
  · have hh:J.val≠(actualHistFaceImage432 r σ.1 I).val:=fun x=>h (Subtype.ext x)
    simp [h,hh]

/-- Entry identity before matrix multiplication: actual transformed
differential between the same two mapped sorted faces. -/
theorem actualHistDnextSignedEntry432 (r:ℕ)(σ:HistSignedCoord)(p:HistMomentum)
    (K:HistFace (r+1))(I:HistFace r):
    histDnext r (histSignedMomentum σ p)
      (actualHistFaceImage432 (r+1) σ.1 K) (actualHistFaceImage432 r σ.1 I)*
        histFaceSignedPhase σ p I.val=
      histFaceSignedPhase σ p K.val*histDnext r p K I:=by
  unfold histDnext
  simp only [actualHistFaceImage432,Equiv.coe_fn_mk,Finset.sum_map]
  rw [Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  have hErase:(K.val.map σ.1.toEmbedding).erase (σ.1 a)=
      (K.val.erase a).map σ.1.toEmbedding:=by
    ext b
    simp only [Finset.mem_erase,Finset.mem_map]
    constructor
    · rintro ⟨hne,c,hc,rfl⟩
      exact ⟨c,⟨fun h=>hne (congrArg σ.1 h),hc⟩,rfl⟩
    · rintro ⟨c,⟨hne,hc⟩,rfl⟩
      exact ⟨fun h=>hne (σ.1.injective h),c,hc,rfl⟩
  simp only [Equiv.toEmbedding_apply]
  rw [hErase]
  have hMap:(K.val.erase a).map σ.1.toEmbedding=I.val.map σ.1.toEmbedding↔K.val.erase a=I.val:=by
    constructor
    · intro h
      ext b
      have he:=congrArg (fun s:Finset (Fin 4)=>σ.1 b∈s) h
      simpa using he
    · intro he
      exact congrArg (fun s:Finset (Fin 4)=>s.map σ.1.toEmbedding) he
  rw [if_congr hMap rfl rfl]
  by_cases h:K.val.erase a=I.val
  · simp only [h,if_true]
    have hnot:a∉I.val:=by rw [←h]; simp
    have hinsert:K.val=insert a I.val:=by rw [←h,Finset.insert_erase ha]
    have hfilter:(K.val.filter (fun b=>b<a))=(I.val.filter (fun b=>b<a)):=by
      rw [hinsert]
      ext b
      simp only [Finset.mem_filter,Finset.mem_insert]
      constructor
      · rintro ⟨rfl|hb,hlt⟩
        · exact (lt_irrefl _ hlt).elim
        · exact ⟨hb,hlt⟩
      · rintro ⟨hb,hlt⟩; exact ⟨Or.inr hb,hlt⟩
    have hfilter':((K.val.map σ.1.toEmbedding).filter (fun b=>b<σ.1 a))=
        ((I.val.image σ.1).filter (fun b=>b<σ.1 a)):=by
      rw [hinsert,Finset.map_insert]
      ext b
      simp only [Finset.mem_filter,Finset.mem_insert,Finset.mem_image,Finset.mem_map]
      constructor
      · rintro ⟨rfl|hb,hlt⟩
        · exact (lt_irrefl _ hlt).elim
        · exact ⟨hb,hlt⟩
      · rintro ⟨hb,hlt⟩; exact ⟨Or.inr hb,hlt⟩
    rw [hfilter,hfilter',actualHistAxisQCovariance432]
    have hs:=actualHistFaceSignedInsert432 σ p I.val a hnot
    rw [←hinsert] at hs
    simp only [actualHistInsertSignInt432,Int.cast_pow,Int.cast_neg,Int.cast_one] at hs
    calc
      _=(((-1:ℂ)^((I.val.image σ.1).filter (fun b=>b<σ.1 a)).card)*
          histFaceSignedPhase σ p I.val*actualHistAxisPhase432 σ p a)*histQ p a:=by ring
      _=_:=by rw [←hs]; ring
  · simp [h]

theorem actualHistDnextSignedCovariance432 (r:ℕ)(σ:HistSignedCoord)(p:HistMomentum):
    histDnext r (histSignedMomentum σ p)*histCohomologicalAction r σ p=
      histCohomologicalAction (r+1) σ p*histDnext r p:=by
  ext J I
  let K:HistFace (r+1):=(actualHistFaceImage432 (r+1) σ.1).symm J
  have hK:actualHistFaceImage432 (r+1) σ.1 K=J:=by simp [K]
  simp only [Matrix.mul_apply,actualHistCohomologicalActionEntry432]
  rw [Finset.sum_eq_single (actualHistFaceImage432 r σ.1 I)]
  · rw [Finset.sum_eq_single K]
    · simp only [if_pos rfl,hK]
      rw [←hK]
      exact actualHistDnextSignedEntry432 r σ p K I
    · intro L _ hL
      have hne:J≠actualHistFaceImage432 (r+1) σ.1 L:=by
        intro h
        exact hL ((actualHistFaceImage432 (r+1) σ.1).injective (h.symm.trans hK.symm))
      simp [hne]
    · simp
  · intro L _ hL
    simp [hL]
  · simp

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualHistDnextSignedCovariance432
