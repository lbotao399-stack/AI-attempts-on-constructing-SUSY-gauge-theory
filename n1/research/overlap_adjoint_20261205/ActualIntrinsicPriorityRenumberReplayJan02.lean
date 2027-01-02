import ActualCorrectedRegionPrioritySourceJan02
import ActualIntrinsicRegionStoredQueryRosterJan02

/-! Numerical region ranks can shift after deleting a truly
unqueried exterior region. Actual hybrid reconstruction
depends only on whether the queried physical owner precedes
the current owner, or is that owner at the newest endpoint.
Use the same original priority representative of each
unchanged raw-owner set. No equality of absolute ranks. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo Step17Source.Occupied.Reindex
open XuGap.NativeSchwartz XuGap.ActualGeneratedSeedGeometry851
open OriginalActualCompletePathMatrix948
noncomputable section
variable {N M:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : PseudoMetricSpace (NativeSite M.val):=nativeCoarseMetric M.val
variable {Seed:Type}[Fintype Seed][LinearOrder Seed]
variable (sites:Seed→Finset (NativeSite M.val))(b:ℕ)
variable (S:Finset Seed)(stencil:Seed→Finset (ActualMidStoredLink432 N))
local notation "Regions"=>actualCorrectedOwnerRegionRosterJan02 sites b S stencil
variable (u:Seed→ℝ)
local notation "inj"=>actualCorrectedRegionPriorityEmbeddingJan02 sites b S stencil u
local notation "rank"=>actualCorrectedPhysicalPriorityOrderJan02 sites b S stencil u

/-- True original rank compares exactly the original sampled
priority (continuous value, then its actual fixed physical
min-seed tie key). There is no numerical word comparison. -/
theorem actualIntrinsicPhysicalPriorityLtJan02(o p:Regions):
    (rank o).val<(rank p).val↔inj o<inj p:=by
  unfold actualCorrectedPhysicalPriorityOrderJan02 actualCorrectedOwnerPriorityOrderJan02
  change _ < _ ↔ _
  simp only [Equiv.trans_apply, ← OrderIso.toEquiv_symm, OrderIso.lt_iff_lt] <;> rfl

/-- The original sampled representative is the minimum
physical seed label in the literal FULL raw-owner fiber.
Unrelated exterior selected labels (or subtype ordinals)
do not change this representative. -/
variable {Raw:Type}[LinearOrder Raw]
variable (raw:Seed→Raw)(hraw:∀x y,x<y↔raw x<raw y)

def actualIntrinsicRegionPhysicalPriorityFiberJan02(o:Regions):Finset Raw:=
  (actualCorrectedRegionSeedFiberJan02 sites b S stencil o).image raw

theorem actualIntrinsicRegionPhysicalPriorityFiberNonemptyJan02(o:Regions):
    (actualIntrinsicRegionPhysicalPriorityFiberJan02 sites b S stencil raw o).Nonempty:=by
  classical
  exact (actualCorrectedRegionSeedFiberNonemptyJan02 sites b S stencil o).image raw

theorem actualIntrinsicRegionPriorityPhysicalSeedJan02(o:Regions):
    raw (actualCorrectedRegionPrioritySeedJan02 sites b S stencil o)=
      (actualIntrinsicRegionPhysicalPriorityFiberJan02 sites b S stencil raw o).min'
        (actualIntrinsicRegionPhysicalPriorityFiberNonemptyJan02 sites b S stencil raw o):=by
  classical
  let Q:=actualCorrectedRegionSeedFiberJan02 sites b S stencil o
  let m:=actualCorrectedRegionPrioritySeedJan02 sites b S stencil o
  let P:=actualIntrinsicRegionPhysicalPriorityFiberJan02 sites b S stencil raw o
  have hm:m∈Q:=Finset.min'_mem _ _
  apply le_antisymm
  · apply Finset.le_min'
    intro y hy
    obtain ⟨x,hx,rfl⟩:=Finset.mem_image.mp hy
    have hmx:m≤x:=Finset.min'_le _ _ hx
    exact le_of_not_gt (fun hlt=>not_lt_of_ge hmx ((hraw x m).mpr hlt))
  · exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨m,hm,rfl⟩)

/-- The fixed physical priority pair represented independently
of selected subtype ordinals: same raw-owner fiber yields
the same pair on the SAME sampled priority field. -/
def actualIntrinsicRegionPhysicalPriorityPairJan02
    (u0:Raw→ℝ)(o:Regions):ℝ×Raw:=
  let p:=(actualIntrinsicRegionPhysicalPriorityFiberJan02 sites b S stencil raw o).min'
    (actualIntrinsicRegionPhysicalPriorityFiberNonemptyJan02 sites b S stencil raw o)
  (u0 p,p)

theorem actualIntrinsicRegionPriorityPairLiteralJan02
    (u0:Raw→ℝ)(o:Regions):
    actualIntrinsicRegionPhysicalPriorityPairJan02 sites b S stencil raw u0 o=
      (u0 (raw (actualCorrectedRegionPrioritySeedJan02 sites b S stencil o)),
        raw (actualCorrectedRegionPrioritySeedJan02 sites b S stencil o)):=by
  unfold actualIntrinsicRegionPhysicalPriorityPairJan02
  rw [←actualIntrinsicRegionPriorityPhysicalSeedJan02 sites b S stencil raw hraw o]

section Hybrid
variable {q q':ℕ}
variable (F F' V V':Paper.GaugeField N)
variable (r:ActualMidStoredLink432 N→Option (Fin q))
variable (r':ActualMidStoredLink432 N→Option (Fin q'))
variable (j:Fin q)(j':Fin q')
variable (e:ActualMidStoredLink432 N)
local notation "hOld"=>fun (x:Fin q)=>x.val<j.val
local notation "hNew"=>fun (x:Fin q)=>x.val<j.val+1
local notation "hOld'"=>fun (x:Fin q')=>x.val<j'.val
local notation "hNew'"=>fun (x:Fin q')=>x.val<j'.val+1

/-- Both old/new endpoint branch bits are preserved when the
queried owner rank changes but its actual ordering and
identity relative to the current raw owner are preserved.
The condition on the actual owner map is pointwise: it
must be obtained from the true local pad/owner query. -/
theorem actualIntrinsicPriorityRenumberBothJan02
    (hn:r e=none↔r' e=none)
    (hrel:∀i i',r e=some i→r' e=some i'→
      (i.val<j.val↔i'.val<j'.val)∧(i=j↔i'=j')):
    ((r e).any (fun i=>decide (hOld i))=(r' e).any (fun i=>decide (hOld' i)))∧
    ((r e).any (fun i=>decide (hNew i))=(r' e).any (fun i=>decide (hNew' i))):=by
  cases he:r e with
  | none=>
    have he':r' e=none:=hn.mp he
    simp [he,he']
  | some i=>
    cases he':r' e with
    | none=>have h:=hn.mpr he';rw [he] at h; contradiction
    | some i'=>
      obtain ⟨hlt,heq⟩:=hrel i i' he he'
      have hle:i.val<j.val+1↔i'.val<j'.val+1:=by
        have eq':i.val=j.val↔i'.val=j'.val:=by
          simpa [Fin.ext_iff] using heq
        omega
      simp [he,he',hlt,hle]

/-- Exact original physical hybrid value replay at both
chronological endpoints on the actual selected fields,
without requiring equality of full selected region counts,
absolute ordinals or outside selection. -/
theorem actualIntrinsicHybridRenumberReplayJan02
    (hn:r e=none↔r' e=none)
    (hrel:∀i i',r e=some i→r' e=some i'→
      (i.val<j.val↔i'.val<j'.val)∧(i=j↔i'=j'))
    (hf:F e=F' e)(hv:V e=V' e):
    actualHybridMidField432 F V r j.val e=actualHybridMidField432 F' V' r' j'.val e∧
    actualHybridMidField432 F V r (j.val+1) e=actualHybridMidField432 F' V' r' (j'.val+1) e:=by
  unfold actualHybridMidField432
  cases he:r e with
  | none=>
    have he':r' e=none:=hn.mp he
    simp [he,he',hf]
  | some i=>
    cases he':r' e with
    | none=>have h:=hn.mpr he';rw [he] at h; contradiction
    | some i'=>
      obtain ⟨hlt,heq⟩:=hrel i i' he he'
      have hle:i.val<j.val+1↔i'.val<j'.val+1:=by
        have eq':i.val=j.val↔i'.val=j'.val:=by
          simpa [Fin.ext_iff] using heq
        omega
      by_cases ho:i.val<j.val <;> by_cases hnew:i.val<j.val+1 <;>
        simp [he,he',ho,hnew,hlt.symm,hle.symm,hf,hv]
section Read
variable {Read:Type}
variable (rF rV q0 rF' rV' q0':ActualMidStoredLink432 N→List Read)

/-- Actual original old/new complete hybrid ordered read
list. Require equality only for the field decoder selected
at that endpoint (unselected physical source not presumed
registered). The true query is retained at both endpoints;
changing a numerical priority ordinal adds no extra read. -/
theorem actualIntrinsicHybridRenumberReadReplayJan02
    (hn:r e=none↔r' e=none)
    (hrel:∀i i',r e=some i→r' e=some i'→
      (i.val<j.val↔i'.val<j'.val)∧(i=j↔i'=j'))
    (hq:q0 e=q0' e)
    (hFold:(r e).any (fun i=>decide (hOld i))=false→rF e=rF' e)
    (hVold:(r e).any (fun i=>decide (hOld i))=true→rV e=rV' e)
    (hFnew:(r e).any (fun i=>decide (hNew i))=false→rF e=rF' e)
    (hVnew:(r e).any (fun i=>decide (hNew i))=true→rV e=rV' e):
    actualOldHybridSignReadMap432 rF rV q0 r j.val e=
      actualOldHybridSignReadMap432 rF' rV' q0' r' j'.val e∧
    actualOldHybridSignReadMap432 rF rV q0 r (j.val+1) e=
      actualOldHybridSignReadMap432 rF' rV' q0' r' (j'.val+1) e:=by
  unfold actualOldHybridSignReadMap432
  cases he:r e with
  | none=>
    have he':r' e=none:=hn.mp he
    have hf:=hFold (by simp [he])
    simp [he,he',hq,hf]
  | some i=>
    cases he':r' e with
    | none=>have h:=hn.mpr he';rw [he] at h; contradiction
    | some i'=>
      obtain ⟨hlt,heq⟩:=hrel i i' he he'
      have hle:i.val<j.val+1↔i'.val<j'.val+1:=by
        have eq':i.val=j.val↔i'.val=j'.val:=by
          simpa [Fin.ext_iff] using heq
        omega
      constructor
      · by_cases ho:i.val<j.val
        · have hv:=hVold (by simp [he,ho])
          simp [he,he',ho,hlt.symm,hq,hv]
        · have hf:=hFold (by simp [he,ho])
          simp [he,he',ho,hlt.symm,hq,hf]
      · by_cases ho:i.val<j.val+1
        · have hv:=hVnew (by simp [he,ho])
          simp [he,he',ho,hle.symm,hq,hv]
        · have hf:=hFnew (by simp [he,ho])
          simp [he,he',ho,hle.symm,hq,hf]
end Read
end Hybrid
end
end Step17Source.Occupied.Marked
