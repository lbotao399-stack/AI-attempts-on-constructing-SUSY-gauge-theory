import NetSelect

/-!
# Closed tests and Borel selection on the actual input and boundary arrays
-/
noncomputable section
open scoped Matrix Matrix.L2OpNorm
open Finset
namespace XuGap.MagneticGrid
namespace FixedNet
open XuGap.ActualFiniteSU2OverlapU01 (SU2 fundamental gaugeHaar)
open XuGap.ActualU1GaugeAdmissionU01 (fund_mul fund_norm_one)
open XuGap.NativePTransitions947
open XuGap.NativePSU2947
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 4000

variable {d : ℕ} {w : Fin d → ℕ}
open scoped Classical
variable {W : Field w} {r s : ℝ} {F : Frames w} {L : List (Frames w)}
    {z t : Vertex w → ZMod 2}
open MeasureTheory

theorem chord_cont : Continuous (fun p : SU2 × SU2 => chord p.1 p.2) := by
  have c : Continuous fundamental := continuous_subtype_val.comp continuous_subtype_val
  exact ((c.comp continuous_fst).sub (c.comp continuous_snd)).norm

theorem chord_closed {X : Type} [TopologicalSpace X] (u v : X → SU2) (r : ℝ)
    (p : Continuous u) (q : Continuous v) : IsClosed {x | chord (u x) (v x) ≤ r} :=
  by
    have a : Continuous fundamental := continuous_subtype_val.comp continuous_subtype_val
    have t : Continuous (fun x => chord (u x) (v x)) :=
      ((a.comp p).sub (a.comp q)).norm
    exact isClosed_le t (continuous_const (y:=r))

theorem fit_closed (w : Fin d → ℕ) (r : ℝ) :
    IsClosed {p : Field w × Frames w | fits p.1 r p.2} := by
  unfold fits
  simp only [Set.setOf_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_iInter fun _ => ?_
  exact chord_closed (X:=Field w × Frames w) (fun p => p.1 x y) (fun p => pureLink p.2 x y) r
    ((continuous_apply y).comp ((continuous_apply x).comp continuous_fst))
    (((continuous_apply x).comp continuous_snd).inv.mul ((continuous_apply y).comp continuous_snd))

theorem retain_closed (w : Fin d → ℕ) (r : ℝ) :
    IsClosed {O : Field w | ∃ F, fits O r F} := by
  have e : {O : Field w | ∃ F, fits O r F} =
      Prod.fst '' {p : Field w × Frames w | fits p.1 r p.2} := by
    ext O
    simp
  rw [e]
  exact isClosedMap_fst_of_compactSpace _ (fit_closed w r)

theorem boundary_closed (r : ℝ) (F : Frames w) :
    IsClosed {W | boundary W r F} := by
  unfold boundary
  simp only [Set.setOf_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun x => isClosed_iInter fun y =>
    isClosed_iInter fun _ => isClosed_iInter fun _ => ?_
  exact chord_closed (X:=Field w) (fun W => W x y) (fun _ => pureLink F x y) r
    ((continuous_apply y).comp (continuous_apply x)) continuous_const

theorem first_borel (r : ℝ) (L : List (Frames w)) :
    Measurable (fun W => first W r L) := by
  induction L with
  | nil => exact measurable_const
  | cons F L ih =>
    simp only [first]
    exact Measurable.ite (boundary_closed r F).measurableSet measurable_const ih

theorem repair_borel (w : Fin d → ℕ) (C : ℕ) (K : ℝ) :
    Measurable fun p : Field w × Field w => patchLinks p.1 p.2 C K := by
  have test : MeasurableSet {p : Field w × Field w | ∃ F, fits p.1 ((C:ℝ)⁻¹) F} :=
    (retain_closed w _).measurableSet.preimage measurable_fst
  have c : Measurable (pureLink (w:=w)) := by
    refine measurable_pi_iff.mpr fun x => measurable_pi_iff.mpr fun y => ?_
    exact (measurable_pi_apply x).inv.mul (measurable_pi_apply y)
  exact Measurable.ite test measurable_fst (c.comp ((first_borel _ _).comp measurable_snd))

end FixedNet
end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.FixedNet.chord_cont
#print axioms XuGap.MagneticGrid.FixedNet.chord_closed
#print axioms XuGap.MagneticGrid.FixedNet.fit_closed
#print axioms XuGap.MagneticGrid.FixedNet.retain_closed
#print axioms XuGap.MagneticGrid.FixedNet.boundary_closed
#print axioms XuGap.MagneticGrid.FixedNet.first_borel
#print axioms XuGap.MagneticGrid.FixedNet.repair_borel
