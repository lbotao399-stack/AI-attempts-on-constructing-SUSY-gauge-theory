import SeedJets.Counts

/-! One possible inverse offset per fine site. A fixed corner of an oriented stored square also retains its six distinct positive plane choices. -/
namespace XuGap.SeedJets
noncomputable section
open scoped BigOperators

open SeedBudget
open ActualFiniteSU2OverlapU01
open ActualStoredFaceSelectorPrice851 (anchor)
open ActualNativeFaceSelectorBall851 (nativeSupDist Index)
open AxialCopies (bad incident cell)
open PatchGap (Plaquette)
open PhysicalWindows (liveLinks)
open NativeSchwartz
variable {l m : ℕ} [NeZero l] [NeZero m] {V : Config m} {δ r t : ℝ}
    {fine : Finset (Plaquette (l*m))} {block : Finset (Link m)}
    {tree : Finset (Link (l*m))}
open Filter Topology WickJets
open ActualNativeSignedRootedPredictor851 (retreat retreat_advance)
open Guarded (unique_site anchor_injective offset)
open AxialCopies (cell_at)

theorem site_slots (o : Index) :
    slots Finset.univ (fun x : Site (l*m) => {anchor (cell l m o x)}) (l^4) := by
  rw [show l^4 = Fintype.card (ActualNativeFaceSelectorBall851.Site l) by
    simp only [ActualNativeFaceSelectorBall851.Site,Fintype.card_fun,Fintype.card_fin,ZMod.card]]
  apply of_injection (fun _ x => offset l m o (anchor x))
  intro x i _ hi j _ hj he
  simp only [Finset.mem_singleton,cell_at] at hi hj
  exact anchor_injective (unique_site o (hi.symm.trans hj) he)

theorem one_corner (o : Index) (f : Plaquette (l*m) → Site (l*m))
    (hf : ∀ p q, p.2 = q.2 → f p = f q → p = q) :
    slots Finset.univ (fun p => {anchor (cell l m o (f p))}) (l^4*6) := by
  rw [show l^4*6 = Fintype.card (ActualNativeFaceSelectorBall851.Site l ×
    {ij : Fin 4 × Fin 4 // ij.1 < ij.2}) by
      rw [Fintype.card_prod,show Fintype.card {ij : Fin 4 × Fin 4 // ij.1 < ij.2} = 6 by decide]
      simp only [ActualNativeFaceSelectorBall851.Site,Fintype.card_fun,Fintype.card_fin,ZMod.card]]
  apply of_injection (fun _ p => (offset l m o (anchor (f p)),p.2))
  intro x i _ hi j _ hj he
  simp only [Finset.mem_singleton,cell_at] at hi hj
  exact hf i j (Prod.mk.inj he).2
    (anchor_injective (unique_site o (hi.symm.trans hj) (Prod.mk.inj he).1))

theorem step_inj {i : Fin 4} {x y : Site m} (h : advance x i = advance y i) : x = y := by
  simpa only [retreat_advance] using congrArg (fun z => retreat z i) h

end
end XuGap.SeedJets
#print axioms XuGap.SeedJets.site_slots
#print axioms XuGap.SeedJets.one_corner
#print axioms XuGap.SeedJets.step_inj
