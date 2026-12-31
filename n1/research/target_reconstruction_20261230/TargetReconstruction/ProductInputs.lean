import TargetReconstruction.Products.Root
import TargetReconstruction.EnergyOnLattice
import TargetReconstruction.Remaining

/-! `RootFromProducts`: the list with bounds on products, one constant for each period, in place of the clause `bounded`. -/

namespace TargetReconstruction
open Matrix Complex MeasureTheory Filter Set Paper
open scoped Topology
noncomputable section

variable {c : SU2 → ℝ} {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {β : ℕ → ℕ → ℝ} {e : ℕ → ℝ}

/-- If the energies tend to zero, one array gives the target. Compare `RemainingArray.bound` and `BoundArray.inputs`. -/
theorem ArrayCore.root (pos : AuxiliaryPositive) (A : ArrayCore c p N β e) (Q : A.Products) (zero : Tendsto e atTop (𝓝 0)) (cutoff : IsCutoff c)
    (period : ∀ m, 0 < p m) (periods : Tendsto p atTop atTop) (cells : ∃ ℓ > 0, ∀ᶠ m in atTop, ∃ H : ℕ, p m = 2 * H * ℓ)
    (sites : ∀ m, Tendsto (fun n => (N m n : ℝ)) atTop atTop) (coupling : ∀ m, Tendsto (β m) atTop atTop) (even : ∀ m, ∀ᶠ n in atTop, Even (N m n).val) :
    Paper.SuperYangMills := by
  have h1 : RightAngle (-1) (-1) := by
    have h : (-1 : SL2).val ∈ unitaryGroup (Fin 2) ℂ := by simp [mem_unitaryGroup_iff]
    exact ⟨h, h, 1, fun y => by simp, fun μ ν => by by_cases h : μ = ν <;> simp [Matrix.one_apply, h]⟩
  obtain ⟨X, ι, hX⟩ := bareArray p N A.Z A.mix A.blocks A.antisymmetric fun m n => A.turns m n _ _ h1
  refine Products.root X cutoff period periods cells sites coupling A.blocks (Q.1 X ι hX) Q.2 (fun φ S hφ hS => ?_) fun φ ψ S W hφ hψ hS hW => ?_
  · exact ⟨rotationFromReference _ _ _ _ _ _ X ι cutoff period hX (referenceFromNull _ _ _ _ _ _ X ι A.ref cutoff period hX A.turns A.equivariant (A.null X ι hX)) φ S hφ hS,
      fun m => (A.comparison X ι hX m).elim fun C => reflectionFromComparison pos _ _ _ _ _ X m cutoff (period m) (even m) C φ S hφ hS, A.many X ι hX φ S hφ hS⟩
  · obtain ⟨ℓ, t, ht, hℓ, h⟩ := A.energy X ι hX φ ψ S W hφ hψ hS hW
    exact h (tendsto_nhds_unique hℓ (zero.comp (hψ.comp ht).tendsto_atTop)).le

/-- The selection is that of `openInputs_of_energy`. -/
theorem rootFromProducts : RootFromProducts := by
  rintro pos ⟨I⟩
  obtain ⟨c, q, hc, hq, H, r, e, all⟩ := Energy.selectionNoGrowth I.P.model I.estimates.good
  have window : volume I.P.model.window ≠ 0 := by
    have h0 := I.estimates.C₁
    have h1 := I.estimates.space
    change volume (Icc (I.P.lo + I.P.C₁) (I.P.hi - I.P.C₁)) ≠ 0
    simp only [Real.volume_Icc, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith
  haveI : NeBot (ae (volume.restrict I.P.model.window)) := ae_neBot.2 fun h => window (Measure.restrict_eq_zero.1 h)
  obtain ⟨δ, ⟨hI, hA, he, s, hs, B, hB⟩, hT⟩ := (all.and (I.arrays c q hc hq)).exists
  obtain ⟨t, v, ht, hv, A, Q⟩ := hT s hs (fun m => H (q (s m)) δ) (fun m => r (q (s m)) δ) (fun m => e (q (s m)) δ) B (fun m => (hA _).1) hB
  have hqs := (hq.comp (hs.comp hv)).tendsto_atTop
  have hct := (hc.comp ht).tendsto_atTop
  exact A.root pos Q (he.comp (hs.comp hv).tendsto_atTop) I.P.cutoff (fun m => I.P.period _) (I.P.periods.comp hqs)
    (I.P.cells.imp fun ℓ h => ⟨h.1, hqs.eventually h.2⟩) (fun m => (I.P.sites _).comp hct)
    (fun m => (I.estimates.weak _ δ (Ioo_subset_Icc_self hI)).comp hct) fun m => hct.eventually (I.even _)

/-- The target from the list with bounds on products. -/
theorem superYangMills_of_products (pos : AuxiliaryPositive) (I : CoreInputs fun a => a.Products) : Paper.SuperYangMills := rootFromProducts pos ⟨I⟩

end
end TargetReconstruction
