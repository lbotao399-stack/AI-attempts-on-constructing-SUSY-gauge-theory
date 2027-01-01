import NativeFlow.Observed
import NativeFlow.Identification

/-! At every configuration and for every Schwartz profile, evaluate a retained solution directly in the lattice field of Products (3). -/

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

variable {tr : Trajectory} {s t i N r q : ℕ}
variable {w : Width} {d : ℕ}
variable (H : History tr w d r q t N)

def History.sumAt (i : ℕ) (v : Label) (f : GoT.Test)
    (U : Config (tr.size i N)) : Obs (tr.size i N) :=
  unscaled tr w i N f U H.terminal (flowing H.after Unit (H.fit v))

theorem cancel_volume (tr : Trajectory) (w : Width) (i N : ℕ) (f : GoT.Test)
    (U : Config (tr.size i N)) (F : Terminal) (y : Rows Field Unit d) :
    observe tr i N f U (out tr w N F d ((mesh tr N ^ 4)⁻¹ • y)) =
      unscaled tr w i N f U F y := by
  rw [map_smul,map_smul,on_lattice,inv_smul_smul₀ (pow_ne_zero _ (mesh_ne tr N))]

theorem History.meaning (i : ℕ) (v : Label) (f : GoT.Test) (U : Config (tr.size i N)) :
    observe tr i N f U (H.native v) = H.sumAt i v f U := by
  rw [H.value,← H.upper.output,cancel_volume]
  rfl

theorem History.measured (i : ℕ) (v : Label) (f : GoT.Test) (U : Config (tr.size i N)) :
    H.sumAt i v f U = unscaled tr w i N f U H.terminal
      (mesh tr r ^ 4 • flowing (H.before ++ H.after) Unit (H.reference v)) := by
  change H.sumAt i v f U = unscaled tr w i N f U H.terminal (mesh tr r ^ 4 • H.pass v)
  rw [H.cancel]
  rfl

theorem History.smear (i : ℕ) (D : Renormalization tr) (v : Label)
    (h : D.ren i N v = H.native v) (f : GoT.Test) (U : Config (tr.size i N)) :
    D.smear i N v f U = H.sumAt i v f U := by
  rw [original,h,H.meaning]

end NativeFlow

#print axioms NativeFlow.cancel_volume
#print axioms NativeFlow.History.meaning
#print axioms NativeFlow.History.measured
#print axioms NativeFlow.History.smear
