import NativeFlow.AtSite

/-! The common linear observation is a sum over sites in the actual torus, with an arbitrary polynomial in every derivative slot. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open ReadingFit
open LatticeGap (Raw Label)
open LatticeCharacter LevelFlow
open LatticeGap (Trajectory Renormalization)
open LatticeDag.OneMap OrderedIndex
open VisibleFlow
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open LatticeGap (polyAt Obs)
namespace NativeFlow

variable {d : ℕ} {J : Label →ₗ[ℂ] Raw}
variable {tr : Trajectory} {s t i N r q : ℕ}
variable {w : Width} {R W : List (Layer Field d)} {A : Start d}
variable {F : Terminal}

def observe (tr : Trajectory) (i N : ℕ) (f : GoT.Test) (U : Config (tr.size i N)) :
    Native →ₗ[ℂ] Obs (tr.size i N) :=
  ∑ x : Site (tr.size i N), mesh tr N ^ 4 • pair (siteTest tr i N f U x)

theorem original (D : Renormalization tr) (i N : ℕ) (v : Label) (f : GoT.Test)
    (U : Config (tr.size i N)) :
    D.smear i N v f U = observe tr i N f U (D.ren i N v) := by
  rw [observe,LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => rfl

def unscaled (tr : Trajectory) (w : Width) (i N : ℕ) (f : GoT.Test)
    (U : Config (tr.size i N)) (F : Terminal) (y : Rows Field Unit d) : Obs (tr.size i N) :=
  ∑ x : Site (tr.size i N), ∑ j : Index Unit d,
    jetValue tr w i N f x j • polyAt 1 U x (F (field j) (y j))

theorem on_lattice (tr : Trajectory) (w : Width) (i N : ℕ) (f : GoT.Test)
    (U : Config (tr.size i N)) (F : Terminal) (y : Rows Field Unit d) :
    observe tr i N f U (out tr w N F d y) =
      mesh tr N ^ 4 • unscaled tr w i N f U F y := by
  rw [observe,LinearMap.sum_apply,unscaled,Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [LinearMap.smul_apply,at_site]

end NativeFlow

#print axioms NativeFlow.original
#print axioms NativeFlow.on_lattice
