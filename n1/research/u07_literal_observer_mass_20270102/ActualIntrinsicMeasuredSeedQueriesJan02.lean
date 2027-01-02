import ActualIntrinsicSeedOwnerQueryJan02

/-! Separate true physical joining membership queries from
the original outsider-footprint observation queries. The
latter can have selected positives outside the local owner
union. They are sampled original fine/noise labels, not
extra intrinsic coefficient indices. All physical Bad(V)
are still retained in the canonical completion. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualChosenSeedSector851
noncomputable section
variable {F B Site:Type}[DecidableEq F][DecidableEq B][DecidableEq Site]
local notation "RawSeed"=>F⊕(B⊕Site)
variable (Q:Finset RawSeed)(Sf:Finset F)(Sn:Finset B)(Bad:Finset Site)
local notation "A"=>actualChosenSeeds Sf Sn Bad
def actualIntrinsicSeedBitsMeasuredJan02:
    ActualIntrinsicSeedBitQueryJan02 (F:=F)(B:=B)(Site:=Site):=
  actualIntrinsicSeedBitsFromOwnersJan02 Q A

theorem actualIntrinsicMeasuredSeedReadExactJan02:
    actualIntrinsicSeedReadJan02 (actualIntrinsicSeedBitsMeasuredJan02 Q Sf Sn Bad)=Q:=
  actualIntrinsicSeedBitsReadEqJan02 Q A

theorem actualIntrinsicMeasuredSeedYesExactJan02:
    actualIntrinsicSeedYesJan02 (actualIntrinsicSeedBitsMeasuredJan02 Q Sf Sn Bad)=A∩Q:=
  actualIntrinsicSeedBitsYesEqJan02 Q A

theorem actualIntrinsicMeasuredSeedBadPresenceJan02:
    actualIntrinsicBadPresenceJan02 (actualIntrinsicSeedBitsMeasuredJan02 Q Sf Sn Bad) Bad:=by
  classical
  ext x
  simp [actualIntrinsicBadPresenceJan02,actualIntrinsicSeedBitsMeasuredJan02,
    actualIntrinsicSeedBitsFromOwnersJan02,actualSeedBadPartMemJan02,actualChosenSeeds]

/-- At every genuinely queried label the literal canonical
completion agrees with the original measured physical selection.
No outside numerical branch-completion condition. -/
theorem actualIntrinsicMeasuredSeedCompletionExactJan02(s:RawSeed)(hs:s∈Q):
    s∈actualIntrinsicSeedCompletionJan02 (actualIntrinsicSeedBitsMeasuredJan02 Q Sf Sn Bad) Bad↔s∈A:=by
  rw [actualIntrinsicSeedBitCompletionJan02 _ _
    (actualIntrinsicMeasuredSeedBadPresenceJan02 Q Sf Sn Bad) s (by
      rwa [actualIntrinsicMeasuredSeedReadExactJan02])]
  rw [actualIntrinsicMeasuredSeedYesExactJan02]
  simp [hs]

variable (Qjoin Qobs own:Finset RawSeed)

/-- Only the true joining query subset may be replaced by
the local raw-owner union. Outsider observer positives
remain actual sampled event bits. This equality permits
overlapping Qjoin/Qobs and therefore proves no double
coordinate or independent auxiliary probability appears. -/
theorem actualIntrinsicMeasuredQueriesSplitJan02
    (hOwner:own⊆A)
    (hJoin:∀s∈Qjoin,s∈A→s∈own):
    A∩(Qjoin∪Qobs)=(own∩Qjoin)∪(A∩Qobs):=by
  classical
  ext s
  simp only [Finset.mem_inter,Finset.mem_union]
  constructor
  · rintro ⟨ha,hj|ho⟩
    · exact Or.inl ⟨hJoin s hj ha,hj⟩
    · exact Or.inr ⟨ha,ho⟩
  · rintro (⟨hown,hj⟩|⟨ha,ho⟩)
    · exact ⟨hOwner hown,Or.inl hj⟩
    · exact ⟨ha,Or.inr ho⟩

/-- Exactly the same measured query data from the original
sector sample: two actual samples agreeing on the union
give the same local query answers, even if an observed
positive is outside the local owner set. -/
theorem actualIntrinsicMeasuredQueryReplayJan02
    (Sf' :Finset F)(Sn':Finset B)(Bad':Finset Site)
    (h:∀s∈Qjoin∪Qobs,s∈A↔s∈actualChosenSeeds Sf' Sn' Bad'):
    actualIntrinsicSeedBitsMeasuredJan02 (Qjoin∪Qobs) Sf Sn Bad=
      actualIntrinsicSeedBitsMeasuredJan02 (Qjoin∪Qobs) Sf' Sn' Bad':=by
  classical
  have hI:A∩(Qjoin∪Qobs)=actualChosenSeeds Sf' Sn' Bad'∩(Qjoin∪Qobs):=by
    ext s
    simp only [Finset.mem_inter]
    exact ⟨fun hs=>⟨(h s hs.2).mp hs.1,hs.2⟩,
      fun hs=>⟨(h s hs.2).mpr hs.1,hs.2⟩⟩
  unfold actualIntrinsicSeedBitsMeasuredJan02 actualIntrinsicSeedBitsFromOwnersJan02
  rw [hI]

/-- Exact canonical activity query reconstruction from the
three actual global-assembly obligations. No sampled outside
sector is added to the original auxiliary integral. Query
classes need not be disjoint. -/
theorem actualIntrinsicCanonicalMeasuredJoinNearHitEqJan02
    (join near hit owners:Finset RawSeed)
    (hj:A∩join=owners∩join)(hn:A∩near=∅)(hno:owners∩near=∅)
    (hh:A∩hit=owners∩hit):
    actualIntrinsicSeedBitsMeasuredJan02 (join∪near∪hit) Sf Sn Bad=
      actualIntrinsicSeedBitsFromOwnersJan02 (join∪near∪hit) owners:=by
  unfold actualIntrinsicSeedBitsMeasuredJan02
  have h:A∩(join∪near∪hit)=owners∩(join∪near∪hit):=by
    simp only [Finset.inter_union_distrib_left,hj,hn,hno,hh]
  unfold actualIntrinsicSeedBitsFromOwnersJan02
  rw [h]

end
end Step17Source.Occupied.Marked
