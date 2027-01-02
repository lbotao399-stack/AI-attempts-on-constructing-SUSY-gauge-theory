/- Insert after the selected prior, path-vector, regional Lw
and physical post receivers. No hAssigned numeric callback.
The only prior premise is the actual previous emitter's
retained read locality, used at the genuine selected role
coefficient and closed chronologically by its source receipt.
Source-only, full native integration still pending. -/
theorem actualExplicitMasterTraceAssignedLocalJan02(anchor:Key)(σ:Signature)
    (ls:actualExplicitGlobalMasterDistinctLocalRosterJan02 anchor σ)
    (odd:Mark→Bool)(out:Finset (SignedSlot NS))
    (z z':(Aσ anchor σ).used→ℝ)
    (h:∀i:actualExplicitMasterTraceNestedUsedJan02 anchor σ ls,z i.val=z' i.val)
    (hNames:Function.Injective regionNames)
    (hPrevLocal:∀U U' q,q∈priorShape.keys→∀I B,
      (∀r0∈priorShape.reads q I,∀l:Link N.val,
        (.raw l:Read)∈priorDecode r0→U l=U' l)→
      priorRaw U q I B=priorRaw U' q I B):
    let p:=actualExplicitMasterLocalRepresentativeJan02 anchor σ ls
    let hp:=actualExplicitMasterLocalRepresentativeMemJan02 anchor σ ls
    let d:=actualExplicitMasterActualLocalAssignmentJan02 anchor σ p hp
    actualExplicitMasterLocalAssignedAtJan02 anchor σ p hp χHard χInt
      (allClassMargins anchor σ ls) odd out d z=
    actualExplicitMasterLocalAssignedAtJan02 anchor σ p hp χHard χInt
      (allClassMargins anchor σ ls) odd out d z':=by
  dsimp only
  have hL:=actualExplicitMasterTracePointLwLocalJan02 anchor σ ls z z' h hNames
  have hP:=actualExplicitMasterTraceChosenPriorLocalJan02 anchor σ ls z z' h hNames hPrevLocal odd
  have hW:=actualExplicitMasterTraceAssignedPathVectorLocalJan02 anchor σ ls z z' h hNames
  have hPost:=actualExplicitMasterTracePostProductLocalJan02 anchor σ ls z z' h
    (fun k hk i j p hkey _=>actualExplicitMasterTracePostGraphRawLocalJan02 anchor σ ls z z'
      h hNames k hk i j p hkey)
    (fun k hk i p hkey _=>actualExplicitMasterTracePostScalarRawLocalJan02 anchor σ ls z z'
      h hNames k hk i p hkey)
  unfold actualExplicitMasterLocalAssignedAtJan02
  dsimp only
  unfold actualOldLaterProvenanceAssignedRead432 actualOldLaterProvenanceAssignedScalar432
  rw [hW,hPost,hP]
  -- After unfolding, the comparison word is read at index 0
  -- in its true one-word Lw object. Equality of that object
  -- transports the dependent Fin index and proof irrelevance
  -- identifies the two existing index-0 proofs.
  rw [hL]
