import NativeDelay.Basis
import NativeBound.Limits
import NullTwist.RawLevels

/-! All global maps implementing the same released columns agree eventually, independently of onsets or early extensions. -/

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
variable {D' : Renormalization tr}

theorem Implements.agree (a : Implements D E J) (b : Implements D' E J)
    (e : WeightTurn.Release E) (n : ℕ) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ v ∈ Label.dim n, D.ren i N v = D'.ren i N v := by
  have k (m : Fin (n+1)) : ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ v,
      PureWeight m v → D.ren i N v = D'.ren i N v := by
    filter_upwards [a m,b m,e m] with i x y z
    filter_upwards [x,y,z] with N p q h
    exact fun v f => (p h v f).trans (q h v f).symm
  filter_upwards [eventually_all.mpr k] with i h
  filter_upwards [eventually_all.mpr h] with N p
  intro v v0
  rw [← parts v0,map_sum,map_sum]
  exact Finset.sum_congr rfl fun m z => p ⟨m,Finset.mem_range.mp z⟩ _ (homogeneous_part m v)

theorem Implements.raw (a : Implements D E J) (b : Implements D' E J)
    (e : WeightTurn.Release E) (v : Label) :
    NullTwist.eventuallyRaw (fam D v) (fam D' v) := by
  obtain ⟨m,t⟩ := exists_dim v
  filter_upwards [a.agree b e m] with i h
  filter_upwards [h] with N k
  exact k _ t

theorem Implements.all_lists (a : Implements D E J) (b : Implements D' E J)
    (e : WeightTurn.Release E) (d : ℕ) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ k, ∀ V : Fin k → Label,
      (∀ j, V j ∈ Label.dim d) → ∀ f, D.corr i N V f = D'.corr i N V f := by
  filter_upwards [a.agree b e d] with i h
  filter_upwards [h] with N p
  exact fun k V g f => same_corr f fun j => p _ (g j)

end NativeDelay

#print axioms NativeDelay.Implements.agree
#print axioms NativeDelay.Implements.raw
#print axioms NativeDelay.Implements.all_lists
