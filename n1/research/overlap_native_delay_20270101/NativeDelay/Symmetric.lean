import NativeDelay.Selection

/-! Criterion for one global map respecting every reflection, parity and the raw quarter turn on all lattices, even the inactive ones. -/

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
open LatticeDag.Symmetry Recon.Quarter

def GeometryTest (J : Columns) : Region := fun d i N =>
  ∀ v, PureWeight d v →
    (∀ μ γ, J d (lrefl μ v) i N γ = sign μ γ • refl μ (J d v i N γ)) ∧
    ∀ γ, rawQuarter (J d v i N γ) = J d (lQuarter v) i N γ

theorem Implements.geometry (a : Implements D E J) (m : Covariant D) (t : Aligned D) :
    Holds E (GeometryTest J) := by
  intro d
  filter_upwards [a d] with i h
  filter_upwards [h] with N f
  intro s v p
  constructor
  · intro μ γ
    rw [← f s v p,← f s _ (p.reflect μ)]
    exact of_covariant m i N μ v γ
  · intro γ
    rw [← f s v p,← f s _ p.phase]
    exact t i N v γ

theorem geometry_iff :
    (∃ D : Renormalization tr, Covariant D ∧ Aligned D ∧ Implements D E J) ↔
      LocalPrices tr E J ∧ Holds E (GeometryTest J) := by
  constructor
  · rintro ⟨_,m,t,h⟩
    exact ⟨h.prices,h.geometry m t⟩
  rintro ⟨a,k⟩
  obtain ⟨c,h,j⟩ := a.select k
  obtain ⟨R,m,t,_,_,_,b⟩ := WeightTurn.one_map h
    (fun d v p i N e => (j d i N e v p).1)
    (fun d v p i N e => (j d i N e v p).2)
  exact ⟨R,m,t,implements_of_switch b⟩

end NativeDelay

#print axioms NativeDelay.Implements.geometry
#print axioms NativeDelay.geometry_iff
