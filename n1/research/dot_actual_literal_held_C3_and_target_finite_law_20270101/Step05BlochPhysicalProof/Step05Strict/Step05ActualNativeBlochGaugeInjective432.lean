import Step05ActualNativeBlochKernelData432

/-! Exact reciprocal gauge statement for every phase including the
unit character: the full gauge map (fine differential and true
centered frame average) is injective and has zero physical reads. -/
namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section

theorem rawTopBlochUnitShiftConstant432(q:RawTopBlochCoord432→ℂ)
    (hq:∀x j,q (rawTopBlochShift432 x j 1)=q x)(x:RawTopBlochCoord432)(j:Fin 4)(k:ℤ):
    q (rawTopBlochShift432 x j k)=q x:=by
  induction k using Int.induction_on with
  | zero=>simp
  | succ k ih=>
    rw [←rawTopBlochShiftAdd432,hq,ih]
  | pred k ih=>
    have h:=hq (rawTopBlochShift432 x j (-(k:ℤ)-1)) j
    rw [rawTopBlochShiftAdd432,show -(k:ℤ)-1+1=-(k:ℤ) by ring,ih] at h
    exact h.symm

theorem rawTopBlochGradientConstant432(q:RawTopBlochCoord432→ℂ)
    (hq:∀x j,q (rawTopBlochShift432 x j 1)=q x)(x:RawTopBlochCoord432):
    q x=q 0:=by
  have hx:rawTopBlochShift432 (rawTopBlochShift432 (rawTopBlochShift432 (rawTopBlochShift432 0 0 (x 0)) 1 (x 1)) 2 (x 2)) 3 (x 3)=x:=by
    funext i
    fin_cases i <;> simp [rawTopBlochShift432]
  rw [←hx]
  repeat rw [rawTopBlochUnitShiftConstant432 q hq]

theorem rawTopBlochGaugeFineLift432 {D:Type}[Fintype D](L:ℕ)(hL:0<L)(u:Fin 4→ℂ)(hu:∀i,u i≠0)
    (offset:D→RawTopBlochCoord432)(q:RawTopBlochCell432 L→ℂ)(x:RawTopBlochCoord432)(j:Fin 4):
    rawTopBlochFineLift432 L hL u (rawTopBlochGaugeData432 L hL u offset q).1 x j=
      rawTopBlochExtend432 L hL u q x-rawTopBlochExtend432 L hL u q (rawTopBlochShift432 x j 1):=by
  let Q:=rawTopBlochExtend432 L hL u q
  let f:=fun x=>rawTopBlochFineLift432 L hL u (rawTopBlochGaugeData432 L hL u offset q).1 x j-
      (Q x-Q (rawTopBlochShift432 x j 1))
  have hf:∀x i,f (rawTopBlochShift432 x i L)=u i*f x:=by
    intro x i
    unfold f Q
    rw [rawTopBlochFineCharacter432 L hL u hu,rawTopBlochShiftComm432 x i j,
      rawTopBlochCellExtendShift432 L hL u hu,rawTopBlochCellExtendShift432 L hL u hu]
    ring
  have hz:∀r:RawTopBlochCell432 L,f (rawTopBlochCellEmbed432 r)=0:=by
    intro r
    unfold f Q rawTopBlochFineLift432 rawTopBlochGaugeData432
    dsimp only
    rw [rawTopBlochCellExtendEmbed432,rawTopBlochCellExtendEmbed432,sub_self]
  exact sub_eq_zero.mp (rawTopBlochCellZero432 L hL u hu f hf hz x)

theorem rawTopBlochGaugeDataInjectiveZero432 {D:Type}[Fintype D][Nonempty D](L:ℕ)(hL:0<L)(u:Fin 4→ℂ)(hu:∀i,u i≠0)
    (offset:D→RawTopBlochCoord432)(q:RawTopBlochCell432 L→ℂ)(h:rawTopBlochGaugeData432 L hL u offset q=0):
    q=0:=by
  let Q:=rawTopBlochExtend432 L hL u q
  have h1:∀x j,Q (rawTopBlochShift432 x j 1)=Q x:=by
    intro x j
    have hh:=rawTopBlochGaugeFineLift432 L hL u hu offset q x j
    rw [h] at hh
    have hz:rawTopBlochFineLift432 L hL u (0:RawTopBlochJoint432 L).1 x j=0:=by
      simp [rawTopBlochFineLift432,rawTopBlochExtend432]
    rw [hz] at hh
    exact (sub_eq_zero.mp hh.symm).symm
  have hconst:=rawTopBlochGradientConstant432 Q h1
  have h2:rawTopBlochSampleMean432 offset Q=0:=by
    have hh:=congrArg Prod.snd h
    change -rawTopBlochSampleMean432 offset Q=0 at hh
    exact neg_eq_zero.mp hh
  unfold rawTopBlochSampleMean432 at h2
  simp_rw [hconst,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h2
  have hD:(Fintype.card D:ℂ)≠0:=by exact_mod_cast Fintype.card_ne_zero
  have h0:Q 0=0:=by
    rw [mul_div_cancel_left₀ _ hD] at h2
    exact h2
  funext r
  have hh:=hconst (rawTopBlochCellEmbed432 r)
  rw [h0] at hh
  simpa [Q,rawTopBlochCellExtendEmbed432] using hh

theorem rawTopBlochGaugePhysicalZero432 {D:Type}[Fintype D](L:ℕ)(hL:0<L)(u:Fin 4→ℂ)(hu:∀i,u i≠0)
    (offset:D→RawTopBlochCoord432)(q:RawTopBlochCell432 L→ℂ):
    (∀r i j,rawTopBlochCurlData432 L hL u (rawTopBlochGaugeData432 L hL u offset q).1 r i j=0)∧
    (∀j,rawTopBlochNoiseData432 L hL u offset (rawTopBlochGaugeData432 L hL u offset q) j=0):=by
  constructor
  · intro r i j
    unfold rawTopBlochCurlData432
    dsimp only
    simp_rw [rawTopBlochGaugeFineLift432 L hL u hu offset q]
    rw [rawTopBlochShiftComm432 (rawTopBlochCellEmbed432 r) i j]
    ring
  · intro j
    unfold rawTopBlochNoiseData432
    rw [rawTopBlochCenteredGradient432 L u offset _
      (rawTopBlochExtend432 L hL u q) (rawTopBlochGaugeFineLift432 L hL u hu offset q)
      (rawTopBlochCellExtendShift432 L hL u hu q)]
    unfold rawTopBlochGaugeData432
    ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopBlochGaugeDataInjectiveZero432
#print axioms Step17Source.Occupied.Marked.rawTopBlochGaugePhysicalZero432
