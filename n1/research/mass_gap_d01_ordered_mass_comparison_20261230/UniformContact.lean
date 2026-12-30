import OrderedMass.OneBox

/-! Uniform control of the scalar on the original boxes and the massive contact proposition. -/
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
variable {X : Notes tr}

theorem choose_small (k : ℕ) (K : ℝ) (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ price k K (t+t+t) + t ≤ η := by
  have h := (price_tendsto k K).eventually (ge_mem_nhds hη)
  have h₀ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have h₁ : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ 1 :=
    Filter.Eventually.filter_mono nhdsWithin_le_nhds (ge_mem_nhds zero_lt_one)
  exact (h₀.and (h₁.and h)).exists

theorem contact_massive (hG : D.G = X.G) (hv : ∀ i N, vac tr i N ≠ 0)
    (hpos : ContactIsLowerN D.G R z R' z')
    (hz : ContactIsLower (tr := massless tr) D.G D.R D.z X.R X.z)
    (hc : InsideComparison R' z' X) (hb : Shorter X) :
    ContactIsLowerN D.G R (tiedScalar R D) R' z' := by
  obtain ⟨p,hp⟩ := hpos
  obtain ⟨q,hq⟩ := hz
  obtain ⟨c,hc⟩ := hc
  obtain ⟨b,hb⟩ := hb
  refine ⟨fun V k => max (max (p V k) (q V)) (max (c V k) (b V k)), ?_⟩
  filter_upwards [hp,hq,hc,hb] with i hp hq hc hb
  intro V k δ M η hV hδ hη
  have hX : ∀ x ∈ V, x ∈ X.G := by rw [← hG]; exact hV
  obtain ⟨K,hK,hb⟩ := hb V k δ M hX hδ
  obtain ⟨a,ha,ha',he⟩ := choose_small k (K+2) hη
  filter_upwards [hp V k δ M a hV hδ ha, hq V k δ M a hV hδ ha,
    hc V k δ M a hX hδ ha, hb] with N hp hq hc hb
  intro w hw
  let r := max (max (p V k) (q V)) (max (c V k) (b V k))
  have hr : (p V k ≤ r ∧ q V ≤ r) ∧ (c V k ≤ r ∧ b V k ≤ r) := by
    simp only [← max_le_iff, r, le_refl]
  exact (tie_class (D := D) (yD := X) (z := z) (hv i N) hK ha ha'
    (fun t ht => hp t (decrease ht hr.1.1)) (fun t ht => hc t (decrease ht hr.2.1))
    (fun t ht => hq t (decrease ht hr.1.2)) (fun t ht => hb t (decrease ht hr.2.2))
    hw).trans he

#print axioms OrderedMass.choose_small
#print axioms OrderedMass.contact_massive

end OrderedMass
end
