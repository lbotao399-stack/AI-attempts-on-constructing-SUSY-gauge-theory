import Step05ActualNativeBlochUnitHodge432

namespace Step17Source.Occupied.Marked
open scoped BigOperators
noncomputable section

theorem rawTopBlochUnitLineHarmonic432(a:RawTopBlochCochain432)(q:RawTopBlochCoord432→ℂ)(H:Fin 4→ℂ)
    (hq:∀x j,a x j=q x-q (rawTopBlochShift432 x j 1)+H j)
    (x:RawTopBlochCoord432)(j:Fin 4)(L:ℕ):
    rawTopBlochLine432 a x j L=q x-q (rawTopBlochShift432 x j L)+(L:ℂ)*H j:=by
  unfold rawTopBlochLine432
  induction L with
  | zero=>simp
  | succ L ih=>
    rw [Finset.sum_range_succ,ih,hq,rawTopBlochShiftAdd432]
    push_cast
    ring

theorem rawTopBlochUnitKernelData432 {D:Type}[Fintype D][Nonempty D](L:ℕ)[NeZero L](hL:0<L)
    (offset:D→RawTopBlochCoord432)(p:RawTopBlochJoint432 L)
    (hc:∀r i j,rawTopBlochCurlData432 L hL rawTopBlochUnitPhase432 p.1 r i j=0)
    (hn:∀j,rawTopBlochNoiseData432 L hL rawTopBlochUnitPhase432 offset p j=0):
    ∃q:RawTopBlochCell432 L→ℂ,rawTopBlochGaugeData432 L hL rawTopBlochUnitPhase432 offset q=p:=by
  obtain ⟨q0,H,hq⟩:=rawTopBlochUnitHodge432 hL p.1 hc
  let Q:=rawTopBlochExtend432 L hL rawTopBlochUnitPhase432 q0
  let A:=rawTopBlochFineLift432 L hL rawTopBlochUnitPhase432 p.1
  have hQ:∀x j,Q (rawTopBlochShift432 x j L)=Q x:=by
    intro x j
    have h:=rawTopBlochCellExtendShift432 L hL rawTopBlochUnitPhase432 (by intro i; simp [rawTopBlochUnitPhase432]) q0 x j
    simpa [Q,rawTopBlochUnitPhase432] using h
  have hzero:∀j,H j=0:=by
    intro j
    have hh:=hn j
    unfold rawTopBlochNoiseData432 rawTopBlochCenteredLine432 at hh
    change (1-rawTopBlochUnitPhase432 j)*p.2+(∑d:D,rawTopBlochLine432 A (offset d) j L)/(Fintype.card D:ℂ)=0 at hh
    simp_rw [rawTopBlochUnitPhase432,sub_self,zero_mul,zero_add,rawTopBlochUnitLineHarmonic432 A Q H hq,hQ,sub_self,zero_add,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
    have hD:(Fintype.card D:ℂ)≠0:=by exact_mod_cast Fintype.card_ne_zero
    have hLL:(L:ℂ)≠0:=by exact_mod_cast hL.ne'
    field_simp at hh
    simpa [mul_eq_zero,hD,hLL] using hh
  let c:=p.2+rawTopBlochSampleMean432 offset Q
  let q1:=fun r:RawTopBlochCell432 L=>q0 r-c
  have hq1:∀x,rawTopBlochExtend432 L hL rawTopBlochUnitPhase432 q1 x=Q x-c:=by
    intro x
    simp [rawTopBlochUnitExtend432,Q,q1]
  refine ⟨q1,Prod.ext ?_ ?_⟩
  · funext r j
    unfold rawTopBlochGaugeData432
    dsimp only
    rw [hq1]
    unfold q1
    have hh:=hq (rawTopBlochCellEmbed432 r) j
    change rawTopBlochExtend432 L hL rawTopBlochUnitPhase432 (fun r=>p.1 r j) (rawTopBlochCellEmbed432 r)=_ at hh
    rw [rawTopBlochCellExtendEmbed432,hzero,add_zero,rawTopBlochCellExtendEmbed432] at hh
    linear_combination -hh
  · unfold rawTopBlochGaugeData432 rawTopBlochSampleMean432
    dsimp only
    simp_rw [hq1,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    have hD:(Fintype.card D:ℂ)≠0:=by exact_mod_cast Fintype.card_ne_zero
    unfold c rawTopBlochSampleMean432
    field_simp
    ring

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopBlochUnitKernelData432
