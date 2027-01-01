import NativeDelay.Realize

/-! Testing finitely many input slots gives simultaneous equality on a whole homogeneous subspace, including all derivative lists at once. -/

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

theorem equality {Y : Type} [AddCommGroup Y] [Module ℂ Y] {F G : Label →ₗ[ℂ] Y}
    (a : ∀ k : Slot d, F (roster d k) = G (roster d k)) :
    ∀ v, PureWeight d v → F v = G v := by
  have b : Space d ≤ LinearMap.ker (F-G) := by
    rw [← exact_span]
    apply Submodule.span_le.mpr
    rintro _ ⟨k,rfl⟩
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr (a k))
  intro v p
  exact sub_eq_zero.mp (LinearMap.mem_ker.mp (b ((pure_iff d v).mp p)))

def column (J : Columns) (d i N : ℕ) : Label →ₗ[ℂ] (Jet →₀ Raw) where
  toFun := fun v => J d v i N
  map_add' := by intro v w; rw [map_add]; rfl
  map_smul' := by intro c v; rw [map_smul]; rfl

def Slots (D : Renormalization tr) (E : Region) (J : Columns) :=
  ∀ d (k : Slot d), ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    E d i N → D.ren i N (roster d k) = J d (roster d k) i N

theorem slots_iff : Slots D E J ↔ Implements D E J := by
  constructor
  · intro a d
    filter_upwards [eventually_all.mpr (a d)] with i p
    filter_upwards [eventually_all.mpr p] with N b
    intro e
    exact equality (F := D.ren i N) (G := column J d i N) (fun k => b k e)
  intro a d k
  filter_upwards [a d] with i h
  filter_upwards [h] with N b
  exact fun e => b e _ (roster_pure d k)

theorem in_slots_iff :
    (∃ D : Renormalization tr, Slots D E J) ↔ LocalPrices tr E J := by
  simp only [slots_iff]
  exact realization_iff

end NativeDelay

#print axioms NativeDelay.equality
#print axioms NativeDelay.slots_iff
#print axioms NativeDelay.in_slots_iff
