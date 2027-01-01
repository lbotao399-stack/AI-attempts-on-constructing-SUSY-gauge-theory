import ActualOldRestoredCorrectionOccurrenceQuotient432

/-! Genuine compressed omitted multiplicity from original selected
flagged support and the actual finite original tuple label fibers.
No numerical denominator is elided: this determines the geometric
positive roster only. Source-only draft. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFlaggedCorrectionOwner851
open scoped BigOperators
noncomputable section
variable {Site F R R':Type}[DecidableEq Site][Fintype F][Fintype R]
  [Fintype R'][DecidableEq R']
variable (B:F→Finset Site)(C:R→Finset Site)(m:R→ℕ)
variable (C':R'→Finset Site)(p:R→R')
variable (hC:∀r,C r=C'(p r))

def actualOldCompressedCorrectionMultiplicity432(q:R'):ℕ:=
  ∑r∈Finset.univ.filter (fun r:R=>p r=q),omittedMultiplicity B C m r

theorem actualOldCompressedCorrectionMultiplicityPos432(q:R'):
    0<actualOldCompressedCorrectionMultiplicity432 B C m p q↔
      q∈actualOldRestoredCompressedCorrectionRoster432 B C m p:=by
  classical
  unfold actualOldCompressedCorrectionMultiplicity432
    actualOldRestoredCompressedCorrectionRoster432
  constructor
  · intro hp
    by_contra hn
    have hz : (∑r∈Finset.univ.filter (fun r:R=>p r=q),omittedMultiplicity B C m r)=0:=by
      apply Finset.sum_eq_zero
      intro r hr
      have he := (Finset.mem_filter.mp hr).2
      by_contra hn'
      exact hn (Finset.mem_image.mpr ⟨r,Finset.mem_filter.mpr
        ⟨Finset.mem_univ _,Nat.pos_of_ne_zero hn'⟩,he⟩)
    omega
  · intro hq
    obtain ⟨r,hr,he⟩:=Finset.mem_image.mp hq
    exact (Finset.mem_filter.mp hr).2.trans_le
      (Finset.single_le_sum (fun _ _=>Nat.zero_le _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,he⟩))

theorem actualOldCompressedCorrectionMultiplicityMeets432(q:R')
    (hq:0<actualOldCompressedCorrectionMultiplicity432 B C m p q):
    ∃f:F,¬Disjoint (B f) (C' q):=by
  obtain ⟨r,hr,he⟩:=Finset.mem_image.mp
    ((actualOldCompressedCorrectionMultiplicityPos432 B C m p q).mp hq)
  have hc:Correction B C m:=⟨r,⟨0,(Finset.mem_filter.mp hr).2⟩⟩
  obtain ⟨f,hf⟩:=actualCorrectionMeets B C m hc
  exact ⟨f,by simpa [hc,hC r,he] using hf⟩

end
end Step17Source.Occupied.Marked
