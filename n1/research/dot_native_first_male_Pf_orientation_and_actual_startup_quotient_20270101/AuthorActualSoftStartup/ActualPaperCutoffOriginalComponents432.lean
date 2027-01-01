import YM.Extra.WILSON_STARTUP.Packets
namespace Paper
open YM YM.RG YM.Wilson YM.Lattice YM.WilsonStartup YM.Ac
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 600000
variable {G:Gauge}{n:Side}
/-- Every actual flagged face is contained in a unique original startup
component, even on a small periodic lattice. This uses the actual overlap
of 2B pads and all four vertices, not a chosen bookkeeping owner. -/
theorem actualPaperBadFaceOriginalOwner432(b:BudgetPoint)(hB:1≤b.B)
    (U:Config G n)(p:Cell n)(hp:b.threshold<G.chord (faceValue U p)):
    ∃! q:Support n,q∈parts b (flags b.threshold U)∧touched p⊆q:=by
  let D:=flags b.threshold U
  have hAll:touched p⊆D:=fun x hx=>(flags_spec _ U x).mpr ⟨p,hx,hp⟩
  have hAnc:p.1∈D:=hAll (anchor_visit p)
  let q:=burst (pad b) D p.1
  have hq:q∈parts b D:=Finset.mem_image_of_mem _ hAnc
  have hT:touched p⊆q:=by
    intro x hx
    have hd:x∈D:=hAll hx
    have hnear:separation p.1 x≤2*b.B:=by
      rw [separation_comm]
      have h:=visit_near p hx
      omega
    have hbond:bonds (pad b) D p.1 x:=⟨hAnc,hd,x,(mem_pad ..).mpr hnear,(mem_pad ..).mpr (by simp)⟩
    exact (bright _ _ _).mpr ⟨hd,.single hbond⟩
  refine ⟨q,⟨hq,hT⟩,?_⟩
  intro z hz
  exact (contains (pad b) hz.1 p.1 (hz.2 (anchor_visit p))).symm
/-- One strictly bad face has exactly one original owner. Consequently any
face multiplier equal to one on good faces splits exactly into the original
startup component-local scalar activities, with no duplicated faces. -/
theorem actualPaperCutoffOriginalComponents432(b:BudgetPoint)(hB:1≤b.B)
    (U:Config G n)(f:Cell n→ℝ)
    (hf:∀p:Cell n,G.chord (faceValue U p)≤b.threshold→f p=1):
    (∏p:Cell n,f p)=
      ∏q∈parts b (flags b.threshold U),∏p:Cell n,if touched p⊆q then f p else 1:=by
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro p _
  by_cases h:G.chord (faceValue U p)≤b.threshold
  · rw [hf p h]
    simp
  · obtain ⟨q,hq,hu⟩:=actualPaperBadFaceOriginalOwner432 b hB U p (lt_of_not_ge h)
    rw [Finset.prod_eq_single_of_mem q hq.1 _,if_pos hq.2]
    intro z hz hne
    rw [if_neg]
    intro hsub
    exact hne (hu z ⟨hz,hsub⟩)
end
end Paper
#print axioms Paper.actualPaperBadFaceOriginalOwner432
#print axioms Paper.actualPaperCutoffOriginalComponents432
