import ActualOriginalMaskFrozenCommonFineJan02

/-! Source-only local equality on the literal corrected mask; the genuine
original good-stencil receipt must establish hclose. No off-cap wedge
identity is inferred. -/
noncomputable section
namespace XuGap.ActualOriginalMaskFrozenCommonFineJan02
open ActualFiniteSU2OverlapU01 ActualNativeCurvatureChord851
 ActualNativeSignedRootedPredictor851 ActualNativeSignedPathStokes948
 ActualRepairedGaugeFrame851 ActualRepairCompatiblePair851
 ActualRepairClippedField851 ActualRepairPathCompatibility851
 ActualReplicaPlaquette851 ActualReplicaParent851 ActualCommonTreeGauge851
variable {n m : ℕ} [NeZero n] [NeZero m]

theorem maskFrozen_unchanged_off_complete_repair_and_clip
    (L : ℕ) (W : Config m) (U V : Config n)
    (assigned : Finset (Link n)) (F : CommonForest n)
    (d0 : ℝ) (hd : 0 < d0) (hd1 : d0 < 1)
    (χ : ℝ → ℝ) (hχ : ∀ s, s ≤ 1 → χ s = 1) (e : Link n)
    (hout : ∀ l ∈ completeFineRead F e, l ∉ assigned)
    (hUV : ∀ l, l ∉ assigned → U l = V l)
    (hclose : chord (gaugeFrame (fun x => (undoTree U F x)⁻¹) U e *
      ((centeredReplica L W : Config n) e)⁻¹) ≤ d0) :
    maskFrozenFine L W U V assigned F d0 χ e = V e := by
  have hh := maskFrozen_link_read_eq L W W U U V U assigned F d0 χ e
    (fun _ _ => rfl)
    (fun l hl ha => False.elim (hout l hl ha)) rfl
  have hf : frozenHybrid assigned U U = U := by
    funext l
    by_cases hl : l ∈ assigned <;> simp [frozenHybrid,hl]
  have he : e ∉ assigned := hout e (by simp [completeFineRead])
  rw [hh,maskFrozenFine,hf,commonFine_exact]
  change rawColumn L W U F d0 χ e = V e
  rw [rawColumn,repairedFineUnchanged L W U (undoTree U F) d0 hd hd1 χ hχ e hclose]
  exact hUV e he

end XuGap.ActualOriginalMaskFrozenCommonFineJan02
#print axioms XuGap.ActualOriginalMaskFrozenCommonFineJan02.maskFrozen_unchanged_off_complete_repair_and_clip
