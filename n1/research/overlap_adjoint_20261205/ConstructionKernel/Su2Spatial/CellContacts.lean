import Su2Spatial.CellMoves

/-! All subwords of the Wick contraction formula, including nonadjacent contractions, are again admissible in the two limits. -/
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

theorem cellTest.letter (x : CoverSlot) (hx : inCell b x.1) :
    cellTest b (fun r _ => gen (boxRow r.geometry.n x)) := by
  convert cellTest.word (fun _ _ => 1) (fun _ : Fin 1 => x)
    (cellCylinder.constant 1) (boundedBorel.const 1) (fun _ => hx) using 1
  funext r U
  simp only [localWord,insertion,blade_head,blade_nil,mul_one,one_smul]

theorem cellTest.chart_word (z : ℂ) (v : Fin k → CoverSlot) (hc : cellCylinder b c)
    (hb : boundedBorel c) (hv : ∀ i, inCell b (v i).1) :
    cellTest b (fun r => chart r z (localWord c v r)) := by
  induction k using Nat.strong_induction_on generalizing c with
  | h k ih =>
    match k with
    | 0 =>
      convert cellTest.word c v hc hb hv using 1
      funext r U
      simp only [localWord,insertion,chart,blade_nil,map_smul,wick_one]
    | 1 =>
      convert cellTest.word c v hc hb hv using 1
      funext r U
      simp only [localWord,insertion,chart,map_smul,wick_single]
    | k+2 =>
      let a := fun j : Fin (k+1) => (fun (r : FixedRegulator) (U : r.gaugeConfig) =>
        c r U * ((-1:ℂ)^j.val * contactForm r.geometry.n
          (boxRow r.geometry.n (v 0)) (boxRow r.geometry.n (v j.succ))))
      have ha (j) : cellCylinder b (a j) := hc.mul ((cellCylinder.constant _).mul
        (cellCylinder.contact (v 0) _ (hv 0) (hv j.succ)))
      have ba (j) : boundedBorel (a j) := by
        apply hb.mul
        intro r
        exact ⟨measurable_const,_,fun _ => le_rfl⟩
      let W := fun (j : Fin (k+1)) (r : FixedRegulator) =>
        chart r z (localWord (a j) (fun i => v (j.succAbove i).succ) r)
      have hw : cellTest b (∑ j, W j) :=
        cellTest.sum _ W (fun j _ => ih k (by omega) (fun i => v (j.succAbove i).succ)
          (ha j) (ba j) (fun _ => hv _))
      have hh := (cellTest.letter (v 0) (hv 0)).mul
        (ih (k+1) (by omega) (fun i => v i.succ) hc hb (fun i => hv i.succ))
      convert hh.sub (hw.smul z) using 1
      funext r
      simp only [localWord,chart_expansion,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,Finset.sum_apply,W,a]

theorem cellTest.change (h : cellTest b P) (z : ℂ) :
    cellTest b (fun r => chart r z (P r)) := by
  induction h with
  | zero =>
    convert cellTest.zero (b:=b) using 1
    funext r U
    simp [chart]
  | word c v hc hb hv => exact chart_word z v hc hb hv
  | add _ _ hf hg =>
    convert hf.add hg using 1
    funext r U
    simp only [chart,Pi.add_apply,map_add]

theorem cellTest.compose (h : cellTest b P) (g : cellTest b Q) :
    cellTest b (fun r => composeChart r (P r) (Q r)) :=
  ((h.change 1).mul (g.change 1)).change (-1)

end Thermal.Su2Construction
end
