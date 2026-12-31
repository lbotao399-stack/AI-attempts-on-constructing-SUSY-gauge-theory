import GapAverage.Products
import TargetReconstruction.EnergyReal

/-!
# The mass gap beside the list with real slopes of the bare coupling

`GapFromFloor` with `RealInputs` in place of `FloorInputs`. The clauses of the gap (`Gap`) are word for word the same. **No clause is new, and none is proved here.** The selection is that of `rootFromReal`.
-/

noncomputable section
open Complex Filter Matrix MeasureTheory Set
open TargetReconstruction
open scoped Topology ComplexConjugate

namespace GapAverage

/-- **The mass gap from `RealInputs` and the clauses of the gap**, both for the limits that the list allows. Conditional: the clauses of `RealInputs`, `Products` and `Gap` are not proved. `AuxiliaryPositive` is proved in `Auxiliary/Positive.lean`. -/
def GapFromReal : Prop :=
  AuxiliaryPositive → Nonempty (RealInputs fun a => a.Products ∧ Gap a) → GapFromTarget.SuperYangMillsWithGap

/-- Use the same selection as in the proof of the root with real slopes. -/
theorem gapFromReal_of (S : Energy.QuotientSmooth) (T : Energy.SelectionReal) : GapFromReal := by
  rintro pos ⟨I⟩
  obtain ⟨δ, hI, c, q, hc, hq, e, he, A, Q, G⟩ := I.select S T
  have hqs := hq.tendsto_atTop
  have hct := hc.tendsto_atTop
  have cutoff := I.P.cutoff
  have period := fun m => I.P.period (q m)
  have h1 : RightAngle (-1) (-1) := by
    have h : (-1 : SL2).val ∈ unitaryGroup (Fin 2) ℂ := by simp [mem_unitaryGroup_iff]
    exact ⟨h, h, 1, fun y => by simp, fun μ ν => by by_cases h : μ = ν <;> simp [Matrix.one_apply, h]⟩
  obtain ⟨X, ι, hX⟩ := bareArray (fun m => I.P.p (q m)) (fun m n => I.P.n (q m) (c n)) A.Z A.mix A.blocks A.antisymmetric fun m n => A.turns m n _ _ h1
  obtain ⟨O, g⟩ := oneLattice_of_products X cutoff period (I.P.periods.comp hqs) (I.P.cells.imp fun ℓ h => ⟨h.1, hqs.eventually h.2⟩) (fun m => (I.P.sites _).comp hct)
    (fun m => (I.estimates.weak _ δ (Ioo_subset_Icc_self hI)).comp hct) A.blocks (Q.1 X ι hX) Q.2
    (fun φ S hφ hS => ⟨rotationFromReference _ _ _ _ _ _ X ι cutoff period hX (referenceFromNull _ _ _ _ _ _ X ι A.ref cutoff period hX A.turns A.equivariant (A.null X ι hX)) φ S hφ hS,
      fun m => (A.comparison X ι hX m).elim fun C => reflectionFromComparison pos _ _ _ _ _ X m cutoff (period m) (hct.eventually (I.even _)) C φ S hφ hS, A.many X ι hX φ S hφ hS⟩)
    fun φ ψ S W hφ hψ hS hW => by
      obtain ⟨ℓ, u, hu, hℓ, h⟩ := G X ι hX φ ψ S W hφ hψ hS hW
      exact h (tendsto_nhds_unique hℓ (he.comp (hψ.comp hu).tendsto_atTop)).le
  exact gapFromWords ⟨O.toWords targetCutoffs firstFromCutoff pointsFromWords convergesFromCutoffs, g⟩

/-- **The mass gap from the list with real slopes and the clauses of the gap.** Conditional, as `GapFromReal` says. -/
theorem gapFromReal : GapFromReal := gapFromReal_of Energy.quotientSmooth Energy.selectionReal

/-- **The mass gap from the list and the clauses of the gap alone.** The exact part of Step 5 is proved (`Step05.auxiliaryPositive`). Conditional: no clause of `RealInputs`, `Products` or `Gap` is proved. -/
theorem superYangMillsWithGap_of_real (h : Nonempty (RealInputs fun a => a.Products ∧ Gap a)) : GapFromTarget.SuperYangMillsWithGap :=
  gapFromReal Step05.auxiliaryPositive h

end GapAverage
