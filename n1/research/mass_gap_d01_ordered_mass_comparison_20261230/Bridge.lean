import OrderedMass.Cutoff
import OrderedMass.UniformContact

/-! The same absolute coefficients imply B7 and supply the uniform estimates needed by massive contact. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact
variable {tr : Trajectory} {R : Renormalization tr} {D : Notes tr} {i N : ℕ}
variable {z y : ℕ → ℕ → Label → Test → ℂ} {w : Word} {d K : ℝ}
open LatticeDag.Ordered
variable {R' : Renormalization tr} {z' : Subtraction} {𝓥 : Finset Label}
variable {k r r' : ℕ} {δ M η : ℝ}
variable {φ : ℂ → ℂ} {a b : ℝ} {S : Word → Prop}
variable {X : Notes tr}

def CoefficientInput (R : Renormalization tr) (z : Subtraction) (D : Notes tr) : Prop :=
  ∃ r : Order, ∀ᶠ i in atTop, ∀ (V : Finset Label) (k : ℕ) (δ M : ℝ),
    (∀ x ∈ V, x ∈ D.G) → 0 < δ → CoefficientWindow R z D i (Plain tr i V k (r V k) δ M)

theorem CoefficientInput.circles (hc : CoefficientInput R z D) : BoxInput R z D := by
  obtain ⟨r,hr⟩ := hc
  exact ⟨r,hr.mono fun _ h V k δ M hV hδ => (h V k δ M hV hδ).test⟩

theorem CoefficientInput.shorter (hc : CoefficientInput R z D) : Shorter D := by
  obtain ⟨r,hr⟩ := hc
  refine ⟨r,?_⟩
  filter_upwards [hr] with i h
  intro V k δ M hV hδ
  obtain ⟨K,hK,hc⟩ := (h V k δ M hV hδ).bound
  exact ⟨K,hK,hc.mono fun _ hb w hw _ => hb w hw⟩

theorem CoefficientInput.mass (hc : CoefficientInput R z D) : MassComparisonO R z D :=
  ordered_box hc.circles

theorem CoefficientInput.contact (hc : CoefficientInput R' z' X)
    (hG : D.G = X.G) (hv : ∀ i N, vac tr i N ≠ 0)
    (hpos : ContactIsLowerN D.G R z R' z')
    (hz : ContactIsLower (tr := massless tr) D.G D.R D.z X.R X.z) :
    ContactIsLowerN D.G R (tiedScalar R D) R' z' :=
  contact_massive hG hv hpos hz (in_box hc.circles) hc.shorter

#print axioms OrderedMass.CoefficientInput
#print axioms OrderedMass.CoefficientInput.circles
#print axioms OrderedMass.CoefficientInput.shorter
#print axioms OrderedMass.CoefficientInput.mass
#print axioms OrderedMass.CoefficientInput.contact

end OrderedMass
end
