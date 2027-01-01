import NativeFlow.Fold
import NativeFlow.Terminal

/-! Evaluate in the native ordered exterior algebra at a fixed configuration and site, before integration. -/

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

def siteTest (tr : Trajectory) (i N : ℕ) (f : GoT.Test) (U : Config (tr.size i N))
    (x : Site (tr.size i N)) (γ : List (Fin 4)) : Raw →ₗ[ℂ] Obs (tr.size i N) :=
  LatticeGap.profile γ f (tr.pos i N x) • (polyAt (tr.a N) U x).toLinearMap

theorem site_value (tr : Trajectory) (i N : ℕ) (f : GoT.Test) (U : Config (tr.size i N))
    (x : Site (tr.size i N)) (y : Native) :
    pair (siteTest tr i N f U x) y =
      y.sum fun γ P => LatticeGap.profile γ f (tr.pos i N x) • polyAt (tr.a N) U x P :=
  evaluate _ _

def jetValue (tr : Trajectory) (w : Width) (i N : ℕ) (f : GoT.Test)
    (x : Site (tr.size i N)) (j : Index Unit d) :=
  radius tr w N ^ order (jet j) * LatticeGap.profile (directions j) f (tr.pos i N x)

theorem at_site (tr : Trajectory) (w : Width) (i N : ℕ) (f : GoT.Test)
    (U : Config (tr.size i N)) (x : Site (tr.size i N)) (F : Terminal) (y : Rows Field Unit d) :
    pair (siteTest tr i N f U x) (out tr w N F d y) =
      ∑ j : Index Unit d, jetValue tr w i N f x j • polyAt 1 U x (F (field j) (y j)) := by
  rw [out,writeAt,LinearMap.comp_apply,at_list]
  apply Finset.sum_congr rfl
  intro j _
  rw [LinearMap.comp_apply,packet F (small j),component,map_smul,map_smul,map_smul]
  change _ • LatticeGap.profile (directions j) f (tr.pos i N x) • polyAt (tr.a N) U x
    (scaled (tr.a N) (F (field j) (y j))) = _
  rw [physical (tr.a_pos N),smul_smul]
  rfl

end NativeFlow

#print axioms NativeFlow.site_value
#print axioms NativeFlow.at_site
