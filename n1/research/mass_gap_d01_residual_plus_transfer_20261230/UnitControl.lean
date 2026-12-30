import MassLift.Scale
import MassLift.WordLimit
import MassLift.Supports
import LatticeDag.XiSymmetry

/-! From separated unit words to all test tuples, at the original order of quantifiers. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open XuGap.CommonOS
open LatticeGap.Xi (Auxiliary SepA SepP tests IterLim corrA)
variable {P : Programme} {X : Auxiliary P} {k : ℕ}

def UnitControl {tr : Trajectory} (R : Renormalization tr) (G : Set Label) : Prop :=
  ∀ {k : ℕ} (V : Fin k → Label), (∀ i, V i ∈ G) →
    ∀ ρ ε : ℝ, 0 < ε → ∃ (𝓥 : Finset Label) (C : ℝ) (r : ℕ),
    (∀ i, V i ∈ 𝓥) ∧ ∀ᶠ i in atTop, ∀ g : Tests k,
      UnitWord 𝓥 k r ε (Metric.closedBall 0 ρ) (BoundsSplit.word V g) →
      ∀ᶠ N in atTop, ‖R.corr i N V g‖ ≤ C

theorem ordinary_control {tr : Trajectory} {R : Renormalization tr} {G : Set Label}
    (b : UnitControl R G) :
    RegionControl (wordArray (corrA R)) G Set.univ ordinaryRelation := by
  intro k V hv K hk
  obtain ⟨ρ,ε,hε,hb,hd⟩ := reserves K hk.1 (ordinary_disjoint hk)
  obtain ⟨𝓥,C,r,h𝓥,h⟩ := b V hv ρ ε hε
  refine ⟨C,norms r,?_⟩
  filter_upwards [h] with i hi f hf
  obtain ⟨g,e,hg⟩ := exact_scale h𝓥 f (fun j => (hf j).trans (hb j))
    (fun j j' hj x hx y hy => hd j j' hj x (hf j hx) y (hf j' hy)) r
  filter_upwards [hi g hg] with N hN
  simp only [wordArray, LatticeDag.Xi.corrA_ofFn, scale_reading R i N V r f g e]
  exact mul_le_mul_of_nonneg_right hN
    (Finset.prod_nonneg fun _ _ => apply_nonneg _ _)

#print axioms MassLift.UnitControl
#print axioms MassLift.ordinary_control

end MassLift
end
