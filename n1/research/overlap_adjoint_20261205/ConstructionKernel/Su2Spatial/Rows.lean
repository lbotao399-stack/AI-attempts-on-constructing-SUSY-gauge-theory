import Su2Spatial.CellHop

/-! A finite family of moving gauge-dependent rows is inserted with its original order, including products of their coefficients. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 OriginalMeasure OriginalMeasure.Occupied WardGram
attribute [local instance] slot_nonzero
set_option maxHeartbeats 700000
set_option maxRecDepth 4000

open Torus
variable {b d k : ℕ} {c a : BoxScalar} {P Q : BoxTest}
variable {r : ℕ → FixedRegulator} {m : ℝ}

theorem cellTest.scalar (hc : cellCylinder b c) (hb : boundedBorel c) :
    cellTest b (fun r U => c r U • (1 : Bra r.slots)) := by
  exact cellTest.word c (fun i : Fin 0 => Fin.elim0 i) hc hb (fun i => Fin.elim0 i)

theorem cellVector.letter {u : BoxVector} (h : cellVector b u) :
    cellTest b (fun r U => gen (u r U)) := by
  induction h with
  | basis i hi => exact cellTest.letter i hi
  | zero =>
    convert cellTest.zero (b:=b) using 1
    funext r U
    simp [gen]
  | add _ _ hf hg =>
    convert hf.add hg using 1
    funext r U
    simp [gen]
  | @smul c u hc _ hf =>
    convert (cellTest.scalar hc.1 hc.2).mul hf using 1
    funext r U
    simp [gen,smul_mul_assoc]

theorem cellTest.moving (v : Fin k → BoxVector) (hc : cellCylinder b c)
    (hb : boundedBorel c) (hv : ∀ i, cellVector b (v i)) :
    cellTest b (fun r => insertion r (c r) (fun U i => v i r U)) := by
  induction k with
  | zero =>
    exact cellTest.scalar hc hb
  | succ k ih =>
    convert (hv 0).letter.mul (ih (fun j => v j.succ) (fun j => hv j.succ)) using 1
    funext r U
    simp only [insertion,blade_head,Pi.mul_apply,mul_smul_comm]

theorem cellTest.polynomial (h : cellTest b P) (p : ℕ) :
    cellTest (b+(1+2*p)) (fun r => dressSource r (partialOverlap p) (P r)) := by
  induction h with
  | zero =>
    simp only [Pi.zero_apply,dressed_zero]
    exact cellTest.zero
  | add _ _ hf hg =>
    simp only [Pi.add_apply,dressed_add]
    exact hf.add hg
  | word c x hc hb hx =>
    simp only [localWord,dressed_word,dressed]
    exact cellTest.moving (fun j r U => boxRow r.geometry.n (x j) ᵥ* partialOverlap p U)
      (hc.mono (Nat.le_add_right _ _)) hb
      (fun j => cellRange.polynomial p (.basis (x j) (hx j)))

end Thermal.Su2Construction
end
