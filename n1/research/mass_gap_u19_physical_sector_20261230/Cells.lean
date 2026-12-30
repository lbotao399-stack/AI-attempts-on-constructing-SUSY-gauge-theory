import LatticeDag.Ordered.Root

/-! The reverse of Ordered.filledCells_of_ordered (Ordered/Bridge.lean
at 9d44747d7). The uniform order of differentiability in ContactIsLower
is essential here. The number of fields can grow with the period. -/
noncomputable section
open Filter GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
namespace PhysicalSector

variable {tr : Trajectory} {D : Notes tr}

theorem ordered_filled (ha : 0 < D.a₀) {R z}
    (hc : Ordered.ContactIsLower (tr := BoundsSplit.massless tr) D.G D.R D.z R z)
    (h : FilledCells D) : Ordered.FilledCellsO (Ordered.swap D R z) := by
  obtain ⟨r', hc⟩ := hc
  intro 𝓥 k m δ h𝓥 hm hδ
  obtain ⟨K, r, hK, h⟩ := h 𝓥 k m δ h𝓥 hm hδ
  refine ⟨K + 1, max r (r' 𝓥), by linarith, ?_⟩
  filter_upwards [h, hc, tr.side_lim.eventually_gt_atTop 0] with i vi hi hs H hH
  have hH0 : H ≠ 0 := by rintro rfl; simp at hH; linarith
  filter_upwards [vi H hH, hi 𝓥 ((BoundsSplit.grid H).card * k) δ 1 1 h𝓥 hδ one_pos] with N a b w hw
  have hℓ : 0 ≤ 2 * (m : ℝ) * D.a₀ := by positivity
  have main := a w (Ordered.Filled.mono_r (le_max_left _ _) hw)
  have err := b w ⟨Ordered.Filled.length_le hw,
    fun p hp => by obtain ⟨_, _, q, _⟩ := hw.mem hp; exact q,
    BoundsSplit.inside hℓ hH subset_rfl hw,
    fun p hp j hj => Ordered.Filled.norm hw p hp j (hj.trans (le_max_right _ _)),
    BoundsSplit.Filled.sep hℓ hδ hw⟩
  have e : (2 * H) ^ 4 ≠ 0 := by positivity
  calc ‖Ordered.wordO R z i N w‖ ≤ ‖wordVal D.R D.z i N w‖ +
      ‖wordVal D.R D.z i N w - Ordered.wordO R z i N w‖ := by
        simpa only [sub_sub_cancel] using
          norm_sub_le (wordVal D.R D.z i N w) (wordVal D.R D.z i N w - Ordered.wordO R z i N w)
    _ ≤ K ^ (2 * H) ^ 4 + 1 ^ (2 * H) ^ 4 := by rw [one_pow]; exact add_le_add main err
    _ ≤ _ := pow_add_pow_le (by linarith) zero_le_one e

theorem vacuum_sub {u : ℕ → ℕ → ℝ} (h : VacuumLower (tr := tr) u)
    {p c : ℕ → ℕ} (hp : StrictMono p) (hc : StrictMono c) :
    VacuumLower (tr := tr.sub p c hp hc) fun i N => u (p i) (c N) := by
  obtain ⟨C, h⟩ := h
  exact ⟨C, (hp.tendsto_atTop.eventually h).mono fun _ a => hc.tendsto_atTop.eventually a⟩

theorem vacuum_same {tr' : Trajectory}
    (e : BoundsSplit.massless tr = BoundsSplit.massless tr')
    {u : ℕ → ℕ → ℝ} (h : VacuumLower (tr := tr') u) : VacuumLower (tr := tr) u := by
  have k : VacuumLower (tr := BoundsSplit.massless tr') u := h
  have m : VacuumLower (tr := BoundsSplit.massless tr) u := e.symm ▸ k
  exact m

#print axioms PhysicalSector.ordered_filled
#print axioms PhysicalSector.vacuum_sub
#print axioms PhysicalSector.vacuum_same
end PhysicalSector
