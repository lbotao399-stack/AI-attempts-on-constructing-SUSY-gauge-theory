-- SPDX-License-Identifier: Apache-2.0
import YM.Independent.ConstructionRun
import YM.MergeProof.South.FinalG

set_option autoImplicit false
noncomputable section
namespace YM.OctoberReview
open YM.PhysicalNext.Repeat.Legato YM.MergeProof.Accent YM.Next.UVStress
open YM.RG YM.Lattice YM.Push YM.Cells

/-- Retain the bounded approximants on the selected family, before October's
projection to the Grill certificate for two-word comparisons. -/
theorem funded_maker {G : Gauge} (hg : G.Simple) {b : ℝ} (hb : 0 < b)
    (f : Extraction.Order) (d m : ℕ) :
    let C := (Independent.fundedRun hg hb).family
    CellHyp C f ∧ Nonempty (Maker C f
      (max m ((Finset.range (d + 1)).sup C.ref)) d) := by
  classical
  let R := Independent.fundedRun hg hb
  let C := R.family
  have ties := (R.again hg).1
  let h := max m ((Finset.range (d + 1)).sup C.ref)
  have later (j : ℕ) (hj : j ≤ d) : C.ref j ≤ h :=
    (Finset.le_sup (f := C.ref) (Finset.mem_range.mpr (by omega : j < d + 1))).trans
      (le_max_right ..)
  let p := Stock.Tabs.chosen C.path.levels 1 ties.tabs h
  have hp : Stock.Tabs.opens C.path.levels 1 h p := Stock.Tabs.opened ..
  have priced (k : ℕ) (v : Entitled C d) :
      ∃ D A, Origin C f h v.val (costHint k) D A := by
    obtain ⟨⟨j,z⟩,hj,real⟩ := v
    exact inTime C p j R.makes z real ties.scrim h ties.tabs hp
      ((later j hj).trans hp.1) (cost_pos k)
  choose D A price using priced
  exact ⟨(Extraction.Wcmain.projects C f R.makes ties.control).cells, ⟨⟨D,A,price⟩⟩⟩

end YM.OctoberReview
#print axioms YM.OctoberReview.funded_maker
