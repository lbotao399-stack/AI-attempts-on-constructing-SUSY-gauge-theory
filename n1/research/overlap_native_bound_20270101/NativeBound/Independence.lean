import NativeBound.Build

/-! All choices on inactive lattices disappear simultaneously on an entire bounded filtration in the specified iterated limit. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open NativeFlow
namespace NativeBound

open WeightTurn
open LatticeGap (Factor wordWeight)
open LatticeDag.Symmetry (coeffL)
variable {tr : Trajectory} {s N r q t d i : ℕ} {w : Width}
variable {A : Design tr}
variable {B : Label →ₗ[ℂ] Raw} {D : Renormalization tr}
variable {B' : Label →ₗ[ℂ] Raw} {D' : Renormalization tr}

theorem Uses.on_level (a : Uses D A B) (b : Uses D' A B')
    (e : ∀ k : Fin (d+1), A.live k i N) (v : Label) (h : v ∈ Label.dim d) :
    D.ren i N v = D'.ren i N v := by
  rw [← parts h,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro n hn
  have z := e ⟨n,Finset.mem_range.mp hn⟩
  exact (a.active (homogeneous_part n v) z).trans (b.active (homogeneous_part n v) z).symm

theorem Uses.agree (a : Uses D A B) (b : Uses D' A B') (c : Release A.live) (d : ℕ) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ v ∈ Label.dim d, D.ren i N v = D'.ren i N v := by
  have e : ∀ᶠ i in atTop, ∀ k : Fin (d+1), ∀ᶠ N in atTop, A.live k i N :=
    eventually_all.mpr fun k => c k
  filter_upwards [e] with i f
  filter_upwards [eventually_all.mpr f] with N g
  exact a.on_level b g

theorem Uses.vanish (a : Uses D A B) (b : Uses D' A B') (c : Release A.live)
    (v : Label) : fam D v - fam D' v ∈ NullTwist.eventualZero := by
  obtain ⟨k,h⟩ := exists_dim v
  filter_upwards [a.agree b c k] with i e
  filter_upwards [e] with N t
  exact sub_eq_zero.mpr (t v h)

end NativeBound

#print axioms NativeBound.Uses.on_level
#print axioms NativeBound.Uses.agree
#print axioms NativeBound.Uses.vanish
