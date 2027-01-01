import LatticeDag.Ordered.Root

/-! Move the ordered comparison across both contacts at the specified length (Ordered.Bridge). -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

open LatticeDag.Ordered XuGap.ActualFiniteSU2OverlapU01

variable {tr : Trajectory}

theorem mass_N {D : Notes tr} {R R' : Renormalization tr} {z z'} {S y}
    (hR : ContactIsLowerN D.G R z R' z') (hD : ContactIsLowerN (tr := massless tr) D.G S y D.R D.z) (h : MassComparisonO R' z' D) :
    MassComparison R z (swap D S y) := by
  obtain ⟨r1, h1⟩ := hR
  obtain ⟨r2, h2⟩ := hD
  intro 𝓥 k ρ ε h𝓥 hε
  obtain ⟨r, h⟩ := h 𝓥 k ρ ε h𝓥 hε
  refine ⟨max r (max (r1 𝓥 k) (r2 𝓥 k)), ?_⟩
  filter_upwards [h, h1, h2, tr.side_lim.eventually_ge_atTop (2 * (ρ + ε))] with i h h1 h2 hs η hη
  filter_upwards [h (η / 3) (by linarith), h1 𝓥 k ε 1 (η / 3) h𝓥 hε (by linarith), h2 𝓥 k ε 1 (η / 3) h𝓥 hε (by linarith)]
    with N h h1 h2 w hw
  have ins : Inside tr i ε w := fun p hp x hx μ => by
    have a := hw.supp p hp hx
    rw [mem_closedBall_zero_iff] at a
    have b := PiLp.norm_apply_le x μ
    rw [Real.norm_eq_abs] at b
    linarith
  have m : ∀ {s}, s ≤ max r (max (r1 𝓥 k) (r2 𝓥 k)) → ∀ p ∈ w, ∀ j ≤ s, SchwartzMap.seminorm ℂ 0 j p.2 ≤ 1 :=
    fun hs p hp j hj => hw.norm p hp j (hj.trans hs)
  have a := h w ⟨hw.len, hw.label, hw.supp, m (le_max_left _ _), hw.sep⟩
  have b := h1 w ⟨hw.len, hw.label, ins, m ((le_max_left _ _).trans (le_max_right _ _)), hw.sep⟩
  have c := h2 w ⟨hw.len, hw.label, ins, m ((le_max_right _ _).trans (le_max_right _ _)), hw.sep⟩
  have e : wordVal R z i N w - wordVal S y i N w = (wordVal R z i N w - wordO R' z' i N w) +
      (wordO R' z' i N w - wordO D.R D.z i N w) - (wordVal S y i N w - wordO D.R D.z i N w) := by ring
  change ‖wordVal R z i N w - wordVal S y i N w‖ ≤ η
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  have := norm_add_le (wordVal R z i N w - wordO R' z' i N w) (wordO R' z' i N w - wordO D.R D.z i N w)
  change ‖wordVal S y i N w - wordO D.R D.z i N w‖ ≤ η / 3 at c
  linarith

end FixedWords

#print axioms FixedWords.mass_N
