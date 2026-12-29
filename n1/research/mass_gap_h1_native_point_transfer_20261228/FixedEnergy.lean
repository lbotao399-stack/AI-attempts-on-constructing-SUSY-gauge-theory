import D4Bridge.SectorReadings

/-! Uniformity at a specified energy follows from vanishing of that exact bounded energy operator. No uniformity of the individual sector witnesses is used. -/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

variable {H W Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    (Z : ContinuumSector J Λ (Bool × W))

def fixedEnergy (e : ℝ) : Prop :=
  0 < e ∧ Z.fields.susy.P 0 Z.fields.vacuum = 0 ∧
      (∀ i, Z.fields.susy.Q i Z.fields.vacuum = 0 ∧ Z.fields.susy.bar i Z.fields.vacuum = 0) ∧
      J.HP e = 0 ∧
      (∀ v : H, J.cut e v = ⟪(Z.fields.vacuum : H),v⟫_ℂ • (Z.fields.vacuum : H)) ∧
      LinearMap.range (J.cut e).toLinearMap =
        Submodule.span ℂ ({(Z.fields.vacuum : H)} : Set H) ∧
      ∀ p ∈ jointSupport J.μ, p = 0 ∨ (0 ≤ p.1 ∧ e^2 ≤ p.1^2 - ‖p.2‖^2)

omit [CompleteSpace H] in
theorem lower_energy_zero {d e : ℝ} (he : e ≤ d) (hz : J.HP d = 0) :
    J.HP e = 0 := by
  simpa [min_eq_left he,hz] using (J.cut_HP e d).symm

theorem fixed_energy_iff (a : sectorConclusion Z) {e : ℝ} (he : 0 < e) :
    fixedEnergy Z e ↔ J.HP e = 0 := by
  constructor
  · exact fun h => h.2.2.2.1
  intro hz
  obtain ⟨d,hd,hP,hQ,hz₀,hproj,_,hs⟩ := a
  obtain ⟨r,m⟩ := J.gap Z.fields.vacuum Z.fields.normalized Z.ground Z.unique
    Z.action.speed he hz
  refine ⟨he,hP,hQ,hz,?_,r,?_⟩
  · intro x
    rw [J.cut_kernel he.le x (by rw [hz]; rfl), ← J.cut_kernel hd.le x (by rw [hz₀]; rfl),hproj]
  · intro p hp
    rcases hs p hp with h | ⟨ht,_⟩
    · exact Or.inl h
    exact (m p hp).imp_right (fun h => ⟨ht,h⟩)

theorem energy_grid (a : sectorConclusion Z) :
    ∃ n : ℕ, fixedEnergy Z ((n:ℝ) + 1)⁻¹ := by
  have keep := a
  obtain ⟨d,hd,_,_,hz,_⟩ := a
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt hd
  exact ⟨n,(fixed_energy_iff Z keep (e := ((n:ℝ)+1)⁻¹) (by positivity)).mpr
    (lower_energy_zero (by simpa only [one_div] using hn.le) hz)⟩

#print axioms XuGap.NativeSchwartz.fixedEnergy
#print axioms XuGap.NativeSchwartz.lower_energy_zero
#print axioms XuGap.NativeSchwartz.fixed_energy_iff
#print axioms XuGap.NativeSchwartz.energy_grid
end XuGap.NativeSchwartz
