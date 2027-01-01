import NativeDelay.Merge

/-! A single renormalization agrees with the original columns eventually exactly when the price test holds at fixed periods. The region may have gaps. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
open NativeBound
namespace NativeDelay

open LatticeGap (Factor wordWeight polyDim)
open LatticeDag.Symmetry (coeffL)
open WeightTurn
variable {tr : Trajectory} {s : ℕ → ℕ → Prop} {J : Columns} {d i N : ℕ} {v : Label}
variable {E : Region} {b : ℕ → Delay} {D : Renormalization tr}

def Implements (D : Renormalization tr) (E : Region) (J : Columns) :=
  ∀ d, ∀ᶠ i in atTop, ∀ᶠ N in atTop, E d i N →
    ∀ v, PureWeight d v → D.ren i N v = J d v i N

theorem implements_of_switch {B : Label →ₗ[ℂ] Raw}
    (e : fam D = WeightTurn.combine (switched (restrict E b) J B)) :
    Implements D E J := by
  intro m
  filter_upwards [keep_late E b m] with i u
  filter_upwards [u] with N z
  exact fun p v h => realized e m v h i N (z.mpr p)

theorem price_of_equal {m : ℕ}
    (g : ∀ᶠ N in atTop, E m i N → ∀ v, PureWeight m v → D.ren i N v = J m v i N) :
    FixedPeriod tr E J m i := by
  constructor
  · filter_upwards [g] with N h
    intro u v p γ
    rw [← h u v p]
    exact D.ren_dim i N m v p.mem γ
  · apply Fine.of_bound
    rintro ⟨k,γ,l⟩ ε p
    have z := roster_pure m k
    obtain ⟨C,h⟩ := D.ren_bound m _ z.mem γ l ε p
    refine ⟨C,?_⟩
    filter_upwards [g] with N e
    intro u
    change ‖coeffL l (J m (roster m k) i N γ)‖ ≤ C * tr.a N ^ (exponent m γ l - ε)
    rw [← e u _ z,budget_eq]
    exact h i N

theorem Implements.prices (a : Implements D E J) : LocalPrices tr E J :=
  fun m => (a m).mono fun _ g => price_of_equal g

theorem LocalPrices.common (a : LocalPrices tr E J) :
    ∃ b, ∀ B, Lift B → ∃! D : Renormalization tr,
      fam D = WeightTurn.combine (switched (restrict E b) J B) ∧ Implements D E J := by
  obtain ⟨c,k⟩ := a.priced
  refine ⟨c,fun B h => ?_⟩
  obtain ⟨R,e,u⟩ := WeightTurn.build k h
  exact ⟨R,⟨e,implements_of_switch e⟩,fun _ b => u _ b.1⟩

theorem realization_iff :
    (∃ D : Renormalization tr, Implements D E J) ↔ LocalPrices tr E J := by
  refine ⟨fun ⟨_,a⟩ => a.prices,fun h => ?_⟩
  obtain ⟨_,f⟩ := h.common
  obtain ⟨B,b⟩ := exists_lift
  obtain ⟨D,⟨_,p⟩,_⟩ := f B b
  exact ⟨D,p⟩

end NativeDelay

#print axioms NativeDelay.implements_of_switch
#print axioms NativeDelay.price_of_equal
#print axioms NativeDelay.Implements.prices
#print axioms NativeDelay.LocalPrices.common
#print axioms NativeDelay.realization_iff
