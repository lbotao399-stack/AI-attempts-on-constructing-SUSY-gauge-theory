import OrderedMass.Letter
import OrderedMass.Paired

/-! One prescription of local factors for all words, and a separate bound on the complete difference. -/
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
variable {i N : ℕ} {V : Finset Label} {S : Word → Prop} {a b c K : ℝ}

def terminal {P : Programme} (D : Notes P.tr) (o : Fields P) (z : Subtraction)
    (i N : ℕ) (V : Finset Label) (S : Word → Prop) (a b c K : ℝ) : Prop :=
  ∃ (φ : ℂ → ℂ) (h : Path o.R o.z (o.notes D) i N V),
    vacuumInput P.tr i N φ b ∧
    ∀ w, S w →
      let f := amplitude (P.tr.β i N) (P.tr.m i N) (h.run w)
      let χ := multiplier P.tr i N φ
      ‖χ 0 * f 0‖ ≤ K ∧ Budget a (change χ f) ∧ rawTest P.R z o.R o.z i N φ c w

theorem terminal_pair (hl : ∀ w, S w → ∀ p ∈ w, p.1 ∈ V)
    (ht : terminal D o z i N V S a b c K) :
    ∃ φ, vacuumInput P.tr i N φ b ∧ ∀ w, S w →
      wordInput o.R o.z (o.notes D) i N φ a K w ∧ rawTest P.R z o.R o.z i N φ c w := by
  obtain ⟨φ,h,hφ,ht⟩ := ht
  refine ⟨φ,hφ,?_⟩
  intro w hw
  obtain ⟨h₀,h₁⟩ := h.both (hl w hw)
  obtain ⟨hK,ha,hc⟩ := ht w hw
  exact ⟨⟨h.run w,h.valid (hl w hw),h₀,h₁,hK,ha⟩,hc⟩

def Stencils {P : Programme} (D : Notes P.tr) (o : Fields P) (z : Subtraction) : Prop :=
  ∃ r : Order, ∀ᶠ i in atTop, ∀ (V : Finset Label) (k : ℕ) (δ M : ℝ),
    (∀ x ∈ V, x ∈ D.G) → 0 < δ →
    ∃ (K : ℝ) (a b c : ℕ → ℝ), 0 ≤ K ∧ Tendsto a atTop (𝓝 0) ∧
      Tendsto b atTop (𝓝 0) ∧ Tendsto c atTop (𝓝 0) ∧ ∀ᶠ N in atTop,
      terminal D o z i N V (Plain P.tr i V k (r V k) δ M) (a N) (b N) (c N) K

theorem Stencils.paired (h : Stencils D o z) : PairedInput D o z := by
  obtain ⟨r,hr⟩ := h
  refine ⟨r,?_⟩
  filter_upwards [hr] with i hi
  intro V k δ M hV hδ
  obtain ⟨K,a,b,c,hK,ha,hb,hc,ht⟩ := hi V k δ M hV hδ
  exact ⟨K,a,b,c,hK,ha,hb,hc,ht.mono fun _ hn => terminal_pair (fun _ hw => hw.label) hn⟩

#print axioms OrderedMass.terminal
#print axioms OrderedMass.terminal_pair
#print axioms OrderedMass.Stencils
#print axioms OrderedMass.Stencils.paired

end OrderedMass
end
