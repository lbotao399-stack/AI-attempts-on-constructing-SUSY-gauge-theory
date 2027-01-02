import Su2Thermal.Bridge

/-! Contact requires equality of the projected sites and colors.
Even non-identical time lifts can contribute to it. -/

open Thermal
set_option maxHeartbeats 1400000
set_option maxRecDepth 4400

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/BoxContact.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
open Torus
variable {n : Shape} {k : ℕ}
variable {d b : ℕ} {l : Shape} {x y : CoverSite}
variable {a c : BoxScalar} {u v : BoxVector} {X Y : BoxTest}

theorem boxRow_single (n : Shape) (i : CoverSlot) :
    boxRow n i = liftSign n i.1 • (Pi.single (projectSlot n i) 1 : Test (Slot n)) := by
  rw [boxRow,← Pi.single_smul',smul_eq_mul,mul_one]

theorem box_contact (hn : 2*d < n.space) (hl : 2*d < l.space) (ht : n.time = l.time)
    (i j : CoverSlot) (hi : inCube d i.1) (hj : inCube d j.1) :
    contactForm n (boxRow n i) (boxRow n j) = contactForm l (boxRow l i) (boxRow l j) := by
  have he : projectSite n i.1 = projectSite n j.1 ↔ projectSite l i.1 = projectSite l j.1 :=
    ⟨project_change hn ht hi hj,project_change hl ht.symm hi hj⟩
  simp only [boxRow_single,map_smul,LinearMap.smul_apply,contact_site,projectSlot,he,smul_smul]
  split
  · rename_i ha
    rw [sign_change hn ht hj hi (he.mpr ha.1).symm]
  · simp

theorem boxVector.contact_basis (i : CoverSlot) (hi : inCube d i.1) (h : boxVector d v) :
    cylinder d (fun r U => contactForm r.geometry.n (boxRow r.geometry.n i) (v r U)) := by
  induction h with
  | basis j hj =>
    intro r s hr hs U V e
    exact box_contact hr hs e.1 i j hi hj
  | zero =>
    intro r s hr hs U V _
    simp
  | add _ _ hf hg =>
    intro r s hr hs U V e
    simp only [Pi.add_apply,map_add,hf r s hr hs U V e,hg r s hr hs U V e]
  | smul ha _ ih =>
    intro r s hr hs U V e
    simp only [map_smul,ha r s hr hs U V e,ih r s hr hs U V e]

theorem boxVector.contact (h : boxVector d u) (g : boxVector d v) :
    cylinder d (fun r U => contactForm r.geometry.n (u r U) (v r U)) := by
  induction h with
  | basis i hi => exact contact_basis i hi g
  | zero =>
    intro r s hr hs U V _
    simp
  | add _ _ hf hg =>
    intro r s hr hs U V e
    simp only [Pi.add_apply,map_add,LinearMap.add_apply,hf r s hr hs U V e,hg r s hr hs U V e]
  | smul ha _ ih =>
    intro r s hr hs U V e
    simp only [map_smul,LinearMap.smul_apply,ha r s hr hs U V e,ih r s hr hs U V e]

end Thermal.Su2Construction
end
end

/-! Rectangular adaptation of n1/research/overlap_adjoint_20261205/ConstructionKernel/Su2Construction/BoxChart.lean at c57c87469. -/
section
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace Thermal.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01
set_option maxHeartbeats 900000
set_option maxRecDepth 4000
open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied
variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}
open Torus
variable {n : Shape} {k : ℕ}
variable {d b : ℕ} {l : Shape} {x y : CoverSite}
variable {a c : BoxScalar} {u v : BoxVector} {X Y : BoxTest}

theorem boxVector.letter (h : boxVector d u) : boxTest d (fun r U => gen (u r U)) := by
  convert boxTest.word (fun _ _ => 1) (fun _ : Fin 1 => u) (cylinder.constant 1)
    (fun _ => h) using 1
  funext r U
  simp only [insertion,blade_head,blade_nil,mul_one,one_smul]

theorem boxTest.chart_word (z : ℂ) (v : Fin k → BoxVector) (hc : cylinder d c)
    (hv : ∀ i, boxVector d (v i)) :
    boxTest d (fun r => chart r z (insertion r (c r) (fun U i => v i r U))) := by
  induction k using Nat.strong_induction_on generalizing c with
  | h k ih =>
    match k with
    | 0 =>
      convert boxTest.word c v hc hv using 1
      funext r U
      simp only [insertion,chart,blade_nil,map_smul,wick_one]
    | 1 =>
      convert boxTest.word c v hc hv using 1
      funext r U
      simp only [insertion,chart,map_smul,wick_single]
    | k+2 =>
      let a := fun j : Fin (k+1) => (fun (r : FixedRegulator) (U : r.gaugeConfig) =>
        c r U * ((-1:ℂ)^j.val * contactForm r.geometry.n (v 0 r U) (v j.succ r U)))
      have ha (j) : cylinder d (a j) :=
        hc.mul ((cylinder.constant _).mul ((hv 0).contact (hv j.succ)))
      let W := fun (j : Fin (k+1)) (r : FixedRegulator) =>
        chart r z (insertion r (a j r) (fun U i => v (j.succAbove i).succ r U))
      have hw : boxTest d (∑ j, W j) :=
        boxTest.sum _ W (fun j _ => ih k (by omega) (fun i => v (j.succAbove i).succ)
          (ha j) (fun _ => hv _))
      have hh := (hv 0).letter.mul (ih (k+1) (by omega) (fun i => v i.succ) hc
        (fun i => hv i.succ))
      convert hh.sub (hw.smul z) using 1
      funext r
      simp only [chart_expansion,Pi.sub_apply,Pi.mul_apply,Pi.smul_apply,Finset.sum_apply,W,a]

theorem boxTest.change (h : boxTest d X) (z : ℂ) :
    boxTest d (fun r => chart r z (X r)) := by
  induction h with
  | zero =>
    convert boxTest.zero (d:=d) using 1
    funext r U
    simp [chart]
  | word c v hc hv => exact chart_word z v hc hv
  | add _ _ hf hg =>
    convert hf.add hg using 1
    funext r U
    simp only [chart,Pi.add_apply,map_add]

theorem boxTest.compose (h : boxTest d X) (g : boxTest d Y) :
    boxTest d (fun r => composeChart r (X r) (Y r)) :=
  ((h.change 1).mul (g.change 1)).change (-1)

end Thermal.Su2Construction
end
end
