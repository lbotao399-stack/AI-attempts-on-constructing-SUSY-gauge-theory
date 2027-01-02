import ComponentBound.Absorption

/-! The signed return is unchanged by the upper bound. The real output norm follows without dividing by the coefficient or by any activity. -/
namespace XuGap.ComponentBound
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open OrderedLinks (turn regular successive)
open Filter Topology MeasureTheory
open scoped ENNReal
variable {m n : ℕ} {V : Config m} {h : Fin n → Link m → Fin 3 → ℝ}
    {Ω : Type} [MeasurableSpace Ω] {ν : Measure Ω}
    {U : Ω → Config m → ℂ}

open FrozenIntegral (Paid average)
variable {I Out : Type} [Fintype I] [Fintype Out]
    {u : Ω → Out → Config m → ℂ} {G : Ω → Out → (I → ℝ) → ℂ}
    {b : ℝ≥0∞} {B : ℝ}

theorem paid (x : Paid ν u G h V b) (le : b ≤ ENNReal.ofReal B) :
    Paid ν u G h V (ENNReal.ofReal B) :=
  ⟨x.1,x.2.1.trans le,x.2.2.1.trans le,ENNReal.ofReal_ne_top⟩

theorem norm (x : Paid ν u G h V (ENNReal.ofReal B)) (hb : 0 ≤ B) :
    (∑ i, ‖successive 1 (average ν u i) h V‖) ≤ B :=
  (ENNReal.ofReal_le_ofReal_iff hb).mp x.2.2.1

end
end XuGap.ComponentBound
#print axioms XuGap.ComponentBound.paid
#print axioms XuGap.ComponentBound.norm
