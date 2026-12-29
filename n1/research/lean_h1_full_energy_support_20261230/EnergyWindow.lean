import OrbitNull

/-!
# A band vanishes exactly when all its vector measures vanish
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
open XuGap
namespace GoT.Energy

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

theorem window (S : JointSpectrum H) {a b : ℝ} (h : a ≤ b) :
    S.read (spectralEvent (Prod.fst ⁻¹' Ioc a b)) = S.cut b - S.cut a := by
  rw [JointSpectrum.cut, JointSpectrum.cut, ← S.sub (energySymbol_bounded b)
    (energySymbol_bounded a)]
  congr 1
  funext p
  by_cases l : p.1 ≤ a
  · simp [spectralEvent,energySymbol,l,l.trans h,not_lt.mpr l]
  · by_cases r : p.1 ≤ b <;> simp [spectralEvent,energySymbol,l,r,lt_of_not_ge l]

theorem flat_iff (S : JointSpectrum H) {a b : ℝ} (h : a ≤ b) :
    S.cut b = S.cut a ↔ ∀ x, S.μ x (Prod.fst ⁻¹' Ioc a b) = 0 := by
  simp_rw [S.event_zero (measurableSet_Ioc.preimage measurable_fst), window S h,
    ContinuousLinearMap.sub_apply,sub_eq_zero]
  exact ⟨fun e _ => by rw [e],fun e => ContinuousLinearMap.ext e⟩

#print axioms GoT.Energy.window
#print axioms GoT.Energy.flat_iff
end GoT.Energy
