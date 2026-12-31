import GapAverage.Products
import TargetReconstruction.EnergyFloor

/-!
# The mass gap beside the list with one magnetic reading for each retained period

`GapFromProducts` with `FloorInputs` in place of `CoreInputs`. The clauses of the gap (`Gap`) are word for word the same. **No clause is new, and none is proved here.** The proof is that of `gapFromProducts`; the selection gives the limits at
the selected periods only, and no other limit is used.
-/

noncomputable section
open Complex Filter Matrix MeasureTheory Set
open TargetReconstruction
open scoped Topology ComplexConjugate

namespace GapAverage

/-- **The mass gap from `FloorInputs` and the clauses of the gap**, both for the limits that the list allows. Conditional: the clauses of `FloorInputs`, `Products` and `Gap` are not proved. `AuxiliaryPositive` is proved in `Auxiliary/Positive.lean`. -/
def GapFromFloor : Prop :=
  AuxiliaryPositive → Nonempty (FloorInputs fun a => a.Products ∧ Gap a) → GapFromTarget.SuperYangMillsWithGap

/-- **The mass gap from the list with `floor` and the clauses of the gap.** The selection is that of `rootFromFloor`. -/
theorem gapFromFloor : GapFromFloor := by
  rintro pos ⟨I⟩
  obtain ⟨c, q, hc, hq, H, r, e, all⟩ := Energy.Floor.selectionFloor I.P.model I.estimates.good
  have window : volume I.P.model.window ≠ 0 := by
    have h0 := I.estimates.C₁
    have h1 := I.estimates.space
    change volume (Icc (I.P.lo + I.P.C₁) (I.P.hi - I.P.C₁)) ≠ 0
    simp only [Real.volume_Icc, ne_eq, ENNReal.ofReal_eq_zero, not_le]
    linarith
  haveI : NeBot (ae (volume.restrict I.P.model.window)) := ae_neBot.2 fun h => window (Measure.restrict_eq_zero.1 h)
  obtain ⟨δ, ⟨hI, hA, he, s, hs, B, hB⟩, hT⟩ := (all.and (I.arrays c q hc hq)).exists
  obtain ⟨t, v, ht, hv, A, Q, G⟩ := hT s hs (fun m => H (s m) δ) (fun m => r (s m) δ) (fun m => e (s m) δ) B (fun m => (hA _).1) hB
  have hqs := (hq.comp (hs.comp hv)).tendsto_atTop
  have hct := (hc.comp ht).tendsto_atTop
  have cutoff := I.P.cutoff
  have period := fun m => I.P.period (q (s (v m)))
  have h1 : RightAngle (-1) (-1) := by
    have h : (-1 : SL2).val ∈ unitaryGroup (Fin 2) ℂ := by simp [mem_unitaryGroup_iff]
    exact ⟨h, h, 1, fun y => by simp, fun μ ν => by by_cases h : μ = ν <;> simp [Matrix.one_apply, h]⟩
  obtain ⟨X, ι, hX⟩ := bareArray (fun m => I.P.p (q (s (v m)))) (fun m n => I.P.n (q (s (v m))) (c (t n))) A.Z A.mix A.blocks A.antisymmetric fun m n => A.turns m n _ _ h1
  obtain ⟨O, g⟩ := oneLattice_of_products X cutoff period (I.P.periods.comp hqs) (I.P.cells.imp fun ℓ h => ⟨h.1, hqs.eventually h.2⟩) (fun m => (I.P.sites _).comp hct)
    (fun m => (I.estimates.weak _ δ (Ioo_subset_Icc_self hI)).comp hct) A.blocks (Q.1 X ι hX) Q.2
    (fun φ S hφ hS => ⟨rotationFromReference _ _ _ _ _ _ X ι cutoff period hX (referenceFromNull _ _ _ _ _ _ X ι A.ref cutoff period hX A.turns A.equivariant (A.null X ι hX)) φ S hφ hS,
      fun m => (A.comparison X ι hX m).elim fun C => reflectionFromComparison pos _ _ _ _ _ X m cutoff (period m) (hct.eventually (I.even _)) C φ S hφ hS, A.many X ι hX φ S hφ hS⟩)
    fun φ ψ S W hφ hψ hS hW => by
      obtain ⟨ℓ, u, hu, hℓ, h⟩ := G X ι hX φ ψ S W hφ hψ hS hW
      exact h (tendsto_nhds_unique hℓ ((he.comp (hs.comp hv).tendsto_atTop).comp (hψ.comp hu).tendsto_atTop)).le
  exact gapFromWords ⟨O.toWords targetCutoffs firstFromCutoff pointsFromWords convergesFromCutoffs, g⟩

end GapAverage
