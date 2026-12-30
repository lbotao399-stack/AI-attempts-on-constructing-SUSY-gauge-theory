import OrderedMass.Scalars

/-! Exactly the scalar fixed by the massive and massless one-point functions. -/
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

theorem delta_tied (R : Renormalization tr) (D : Notes tr) (z : Subtraction)
    (hv : vac tr i N ≠ 0) (p : Mark) :
    delta (tiedScalar R D) z i N p =
      wordVal R z i N [p] - wordVal D.R D.z i N [p] := by
  rcases p with ⟨V,f⟩
  rw [wordVal_single R z hv]
  unfold delta tiedScalar
  exact sub_right_comm _ _ _

theorem delta_bound (hv : vac tr i N ≠ 0) {p : Mark} {x y : ℂ} {a b c : ℝ}
    (hx : ‖wordVal R z i N [p] - x‖ ≤ a) (hy : ‖x - y‖ ≤ b)
    (hz : ‖wordVal D.R D.z i N [p] - y‖ ≤ c) :
    ‖delta (tiedScalar R D) z i N p‖ ≤ a + b + c := by
  rw [delta_tied _ _ _ hv]
  rw [norm_sub_rev] at hz
  exact (norm_sub_le_norm_sub_add_norm_sub _ y _).trans <| add_le_add
    ((norm_sub_le_norm_sub_add_norm_sub _ x _).trans (add_le_add hx hy)) hz

theorem price_tendsto (k : ℕ) (K : ℝ) :
    Tendsto (fun t : ℝ => price k K (t+t+t) + t) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous fun t : ℝ => price k K (t+t+t) + t := by
    unfold price
    fun_prop
  have h' := (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  simpa [price] using h'

theorem price_small (k : ℕ) (K : ℝ) {η : ℝ} (hη : 0 < η) :
    ∃ t : ℝ, 0 < t ∧ price k K (t+t+t) + t ≤ η := by
  have h := (price_tendsto k K).eventually (ge_mem_nhds hη)
  have h₀ : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hk⟩ := (h₀.and h).exists
  exact ⟨t,ht,hk⟩

#print axioms OrderedMass.delta_tied
#print axioms OrderedMass.delta_bound
#print axioms OrderedMass.price_tendsto
#print axioms OrderedMass.price_small

end OrderedMass
end
