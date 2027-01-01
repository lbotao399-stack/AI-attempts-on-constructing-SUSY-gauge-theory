import NativeBound.Independence

/-! The same finite-period box works for all inactive choices, in the order used by the lattice limit. -/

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
open LatticeGap (Vacua IsLatticeLimit)
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01

theorem same_corr {k : ℕ} {V : Fin k → Label} (f : Fin k → GoT.Test)
    (h : ∀ j, D.ren i N (V j) = D'.ren i N (V j)) :
    D.corr i N V f = D'.corr i N V f := by
  have e (j : Fin k) : D.smear i N (V j) (f j) = D'.smear i N (V j) (f j) := by
    funext U
    unfold Renormalization.smear
    rw [h j]
  unfold Renormalization.corr Renormalization.field
  simp_rw [e]

theorem Uses.correlations (a : Uses D A B) (b : Uses D' A B') (c : Release A.live)
    {k : ℕ} (V : Fin k → Label) :
    ∀ᶠ i in atTop, ∀ᶠ N in atTop, ∀ f, D.corr i N V f = D'.corr i N V f := by
  have m : ∀ᶠ i in atTop, ∀ j, ∀ᶠ N in atTop, D.ren i N (V j) = D'.ren i N (V j) := by
    refine eventually_all.mpr fun j => ?_
    obtain ⟨n,z⟩ := exists_dim (V j)
    filter_upwards [a.agree b c n] with i p
    filter_upwards [p] with N g
    exact g _ z
  filter_upwards [m] with i p
  filter_upwards [eventually_all.mpr p] with N h
  exact fun f => same_corr f h

theorem Uses.transfer (a : Uses D A B) (b : Uses D' A B') (c : Release A.live)
    {v : Vacua} (e : IsLatticeLimit D v) : IsLatticeLimit D' v := by
  refine ⟨?_,e.continues,e.onto,e.dim,e.star,e.bounded,e.null⟩
  obtain ⟨box,m⟩ := e.converges
  refine ⟨box,fun k V f o => ?_⟩
  obtain ⟨l,z⟩ := m k V f o
  refine ⟨?_,z⟩
  filter_upwards [l,a.correlations b c V] with i t p
  exact t.congr' (p.mono fun N q => q f)

theorem Uses.limit_iff (a : Uses D A B) (b : Uses D' A B') (c : Release A.live)
    (v : Vacua) : IsLatticeLimit D v ↔ IsLatticeLimit D' v :=
  ⟨a.transfer b c,b.transfer a c⟩

end NativeBound

#print axioms NativeBound.same_corr
#print axioms NativeBound.Uses.correlations
#print axioms NativeBound.Uses.transfer
#print axioms NativeBound.Uses.limit_iff
