import AxialCurrent.Inputs
import LatticeSymm.Names

/-! With the original two clover columns the additional level check is automatic. The remaining laws are evaluated on the same theory, with the prescribed coefficients fixed across all components. -/

noncomputable section

open Filter Topology Set Function
open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.Split
open LatticeDag.NameList LatticeDag.RingSplit Recon.Quarter
open LatticeDag.RingSplit.FreeModel (freeM)
open scoped SchwartzMap ComplexConjugate InnerProductSpace
open MeasureTheory LatticeDag.Action LatticeDag.Charges LatticeDag.WardLabels
open LatticeDag.Flow
open LatticeDag.Xi LatticeDag.Decay
open TraceSpin
open LatticeDag.Construct LatticeOpen
namespace AxialCurrent

variable {P : Programme} {op : Selection P.R → Moves} {n : Names} {o : Ordered.Fields P}

def Measured (P : Programme) : Prop :=
  ∀ s, EnergyZero (P.limit s).T → ∃ a : ℝ, TwoT (withNumbers (P.limit s).T a 0 0)

theorem graded (hn : ∀ μ i, n.J μ i ∈ Label.dim 7)
    (law : ∀ G t, Theories P op n o G t → Measured (withLimit P t)) :
    ∀ G t, Theories P op n o G t → LatticeFacts (withLimit P t) ⟨opsOf op,G⟩ →
      TwoMultiplet (withLimit P t) := by
  intro G t h l s e
  exact ⟨low_of_names l LatticeOpen.closed.closed h.chosen h.named hn s,law G t h s e⟩

theorem clover {x y : ℂ} (j : n.J = LatticeSymm.current x y)
    (law : ∀ G t, Theories P op n o G t → Measured (withLimit P t)) :
    QuarterCurrent n ∧
    ∀ G t, Theories P op n o G t → LatticeFacts (withLimit P t) ⟨opsOf op,G⟩ →
      TwoMultiplet (withLimit P t) :=
  ⟨LatticeSymm.current_law j,graded (by rw [j]; exact LatticeSymm.current_dim x y) law⟩

theorem original (x y : ℂ) (n : Names) (name : LatticeDag.Xi.PlusName n)
    (hφ : n.φ ∈ Label.dim 6) (hR : ∀ μ, n.R μ ∈ Label.dim 6)
    (hδ : ∀ α k, ∀ V ∈ Label.dim k, n.δ α V ∈ Label.dim (k + 1))
    (law : ∀ G t, Theories P op (LatticeSymm.names x y n) o G t → Measured (withLimit P t)) :
    let m := LatticeSymm.names x y n
    ListConditions m ∧ QuarterCurrent m ∧
    ∀ G t, Theories P op m o G t → LatticeFacts (withLimit P t) ⟨opsOf op,G⟩ →
      TwoMultiplet (withLimit P t) :=
  ⟨(LatticeSymm.named_list x y n name hφ hR hδ).1,clover (x := x) (y := y) rfl law⟩

end AxialCurrent

#print axioms AxialCurrent.graded
#print axioms AxialCurrent.clover
#print axioms AxialCurrent.original
