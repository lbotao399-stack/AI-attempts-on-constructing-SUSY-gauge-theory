import ChargeLimit.PowerLimit

/-! Any nonzero power limit has to be visible in one specified
diagonal with nonzero test integral. This uses no assumption about
asymptotic homogeneity other than the proposed limit itself. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped Topology
namespace ChargeLimit.Ordered
open Physical

variable {T : QuantumTheory} (W : IsWightman T) {d : ℝ} {L : Test → Test → ℂ}
  (p : PowerLimit (vacuumNumber (kin W)) d L) {g : Test}

lemma magnify_diagonal (d : ℝ) {s r : ℝ} (hs : 0 < s) (hr : 0 < r) (a : X) (g : Test) :
    ↑(r^(-d)) * magnify (vacuumNumber (kin W)) d s
      (mirror (shiftBy a (dilate r g))) (shiftBy a (dilate r g)) =
    magnify (vacuumNumber (kin W)) d (s*r) (mirror g) g := by
  rw [diagonal_eq W d hs,diagonal_eq W d (mul_pos hs hr),dilate_shift hs,dilate_dilate hs hr,
    fluctuation_translate,LinearIsometryEquiv.norm_map,Real.mul_rpow hs.le hr.le,Complex.ofReal_mul]
  ring

include p
theorem PowerLimit.diagonal (g : Test) {r : ℝ} (hr : 0 < r) (a : X) :
    ↑(r^(-d)) * L (mirror (shiftBy a (dilate r g))) (shiftBy a (dilate r g)) =
      L (mirror g) g := by
  have ht : Tendsto (fun s => s*r) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,eventually_mem_nhdsWithin.mono fun s hs => mul_pos hs hr⟩
    have hh : Tendsto id (𝓝[>] (0:ℝ)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using hh.mul_const r
  refine tendsto_nhds_unique (((p _ _).const_mul _).congr' ?_) ((p (mirror g) g).comp ht)
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact magnify_diagonal W d hs hr a g

theorem PowerLimit.detect (hu : (∫ a, g a) ≠ 0)
    (hne : ∃ u v, L u v ≠ 0) : L (mirror g) g ≠ 0 := by
  intro he
  obtain ⟨u,v,hv⟩ := hne
  obtain ⟨G,hG⟩ := p.form W u
  apply hv
  rw [← hG]
  refine total_dilates G hu ?_ v
  intro r hr a
  have hz := p.diagonal W g hr a
  rw [he] at hz
  have h₀ := (mul_eq_zero.mp hz).resolve_left
    (Complex.ofReal_ne_zero.mpr (Real.rpow_pos_of_pos hr (-d)).ne')
  exact (congrFun hG _).trans (p.null W h₀ u)

end ChargeLimit.Ordered
