import OrderedMass.Raw
import OrderedMass.Programme

/-! A common numerical series for the vacuum, every ordered word and every contact difference. -/
noncomputable section
namespace OrderedMass
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact
open LatticeDag.Ordered
variable {P : Programme} {D : Notes P.tr} {o : Fields P} {z : Subtraction}
variable {i : ℕ} {S : Word → Prop}

def PairedWindow {P : Programme} (D : Notes P.tr) (o : Fields P) (z : Subtraction)
    (i : ℕ) (S : Word → Prop) : Prop :=
  ∃ (K : ℝ) (a b c : ℕ → ℝ), 0 ≤ K ∧ Tendsto a atTop (𝓝 0) ∧ Tendsto b atTop (𝓝 0) ∧
    Tendsto c atTop (𝓝 0) ∧ ∀ᶠ N in atTop, ∃ φ, vacuumInput P.tr i N φ (b N) ∧
      ∀ w, S w → wordInput o.R o.z (o.notes D) i N φ (a N) K w ∧
        rawTest P.R z o.R o.z i N φ (c N) w

theorem PairedWindow.coefficients (h : PairedWindow D o z i S) :
    CoefficientWindow o.R o.z (o.notes D) i S := by
  obtain ⟨K,a,b,_,hK,ha,hb,_,h⟩ := h
  refine ⟨K,a,b,hK,ha,hb,?_⟩
  filter_upwards [h] with N h
  obtain ⟨φ,hφ,h⟩ := h
  exact ⟨φ,hφ,fun w hw => (h w hw).1⟩

theorem PairedWindow.contacts (h : PairedWindow D o z i S) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N in atTop, ∀ w, S w → ‖wordVal P.R z i N w - wordO o.R o.z i N w‖ ≤ η := by
  obtain ⟨_,_,b,c,_,_,hb,hc,h⟩ := h
  filter_upwards [h,hb.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2)),
    hc.eventually (ge_mem_nhds (half_pos hη))] with N h hb hc
  obtain ⟨φ,hφ,h⟩ := h
  intro w hw
  exact (raw_comparison hφ hb (h w hw).2).trans (by change c N ≤ η/2 at hc; linarith)

def PairedInput {P : Programme} (D : Notes P.tr) (o : Fields P) (z : Subtraction) : Prop :=
  ∃ r : Order, ∀ᶠ i in atTop, ∀ (V : Finset Label) (k : ℕ) (δ M : ℝ),
    (∀ x ∈ V, x ∈ D.G) → 0 < δ → PairedWindow D o z i (Plain P.tr i V k (r V k) δ M)

theorem PairedInput.ordered (hp : PairedInput D o z) :
    CoefficientInput o.R o.z (o.notes D) := by
  obtain ⟨r,hr⟩ := hp
  exact ⟨r,hr.mono fun _ h V k δ M hV hδ => (h V k δ M hV hδ).coefficients⟩

theorem PairedInput.raw (hp : PairedInput D o z) :
    ContactIsLowerN D.G P.R z o.R o.z := by
  obtain ⟨r,hr⟩ := hp
  exact ⟨r,hr.mono fun _ h V k δ M _ hV hδ hη => (h V k δ M hV hδ).contacts hη⟩

theorem source_pair (hp : PairedInput D o z)
    (h0 : ContactIsLower (tr := massless P.tr) D.G D.R D.z (atZero o.R0) o.z0) :
    Sources D o z :=
  ⟨hp.ordered,hp.raw,h0⟩

#print axioms OrderedMass.PairedWindow
#print axioms OrderedMass.PairedWindow.coefficients
#print axioms OrderedMass.PairedWindow.contacts
#print axioms OrderedMass.PairedInput
#print axioms OrderedMass.PairedInput.ordered
#print axioms OrderedMass.PairedInput.raw
#print axioms OrderedMass.source_pair

end OrderedMass
end
