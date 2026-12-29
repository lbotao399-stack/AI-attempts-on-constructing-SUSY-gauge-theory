import EnergyClass
import EnergyLaw

/-!
# The collective spectral class and strict growth of positive energy cuts
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
open XuGap
namespace GoT.Energy

open GoT.Ward GoT.Physical
variable {T : Theory}

theorem support : EnergySupport := by
  intro T h
  obtain ⟨M⟩ := model_exists h
  obtain ⟨pos, _, _, _, _, spectrum, _⟩ := calibrated h
  refine ⟨threshold T,pos,spectrum, exists_unique M.toBase, ?_, ?_⟩
  · intro x μ law
    rw [unique law (represents M.toBase x)]
    exact ground M x
  · intro s hs
    exact (law_test M.toBase s).trans (classification h M hs)

theorem active (h : SYM T) (M : Model T) {a b : ℝ} (ea : threshold T ≤ a) (ab : a < b) :
    M.J.cut b ≠ M.J.cut a := by
  intro eq
  have p := (flat_iff M.J ab.le).mp eq
  have low := ((classification h M (s := Ioc a b) measurableSet_Ioc).mp
    (show ∀ x, marginal M.toBase x (Ioc a b) = 0 from fun x =>
     (Measure.map_apply measurable_fst measurableSet_Ioc).trans (p x))).2
  rw [inter_eq_left.mpr (show Ioc a b ⊆ Ioi (threshold T) from
      fun _ hs => lt_of_le_of_lt ea hs.1), Real.volume_Ioc] at low
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr ab)).ne' low

#print axioms GoT.Energy.support
#print axioms GoT.Energy.active
end GoT.Energy
