import NativeFlow.OnBox

/-! Pair arbitrary fitted histories on one lattice. Preserve the order of all slots, the undivided vacuum, the mass and the scalar subtraction in each field. -/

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

def History.centered (i : ℕ) (v : Label) (f : GoT.Test) (U : Config (tr.size i N)) :=
  H.sumAt i v f U - algebraMap ℂ _
    (LatticeGap.expect (tr.β i N) (tr.m i N) (H.sumAt i v f))

variable {H} {D : Renormalization tr} {v : Label}

theorem Fits.center (h : Fits H D i v) (f : GoT.Test) (U : Config (tr.size i N)) :
    exterior _ (D.field i N v f U) = exterior _ (H.centered i v f U) := by
  rw [Renormalization.field,History.centered,map_sub,map_sub,h.exterior_value,h.value]

theorem Fits.ordered (h : Fits H D i v) (f : GoT.Test) (U : Config (tr.size i N)) :
    exterior _ (LatticeDag.Ordered.order (D.smear i N v f U)) =
      exterior _ (LatticeDag.Ordered.order (H.sumAt i v f U)) :=
  NullTwist.order_congr (h.exterior_value f U)

variable {k : ℕ} {V : Fin k → Label}
    {u : Fin k → Width} {a b c m : Fin k → ℕ}
    {T : ∀ j : Fin k, History tr (u j) (a j) (b j) (c j) (m j) N}

theorem correlation (h : ∀ j, Fits (T j) D i (V j)) (f : Fin k → GoT.Test) :
    D.corr i N V f = LatticeGap.expect (tr.β i N) (tr.m i N) fun U =>
      (List.ofFn fun j => (T j).centered i (V j) (f j) U).prod := by
  apply NullTwist.expect_congr
  intro U
  rw [map_list_prod,map_list_prod,List.map_ofFn,List.map_ofFn]
  exact congrArg (fun y : Fin k → _ => (List.ofFn y).prod)
    (funext fun j => (h j).center (f j) U)

end NativeFlow

#print axioms NativeFlow.Fits.center
#print axioms NativeFlow.Fits.ordered
#print axioms NativeFlow.correlation
