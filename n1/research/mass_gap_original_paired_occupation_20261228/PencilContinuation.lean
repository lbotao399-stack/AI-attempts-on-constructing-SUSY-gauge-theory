import XuGap.PairTraceReal
import XuGap.NonnegativeEnd
import XuGap.PositiveCone

/-!
# Calibrating the sign without mass regularization

Move first along the D = 1 edge, next along the Z = 1 edge.
Only the final segment uses the overlap relation and positivity.
-/

noncomputable section
open Matrix
open scoped ComplexConjugate Matrix.L2OpNorm
namespace XuGap
open ActualFiniteSU2OverlapU01

open scoped ComplexOrder

variable {n : ℕ} [NeZero n] {D Z : Op n}

def pairSegment (A B : Op n) (t : ℝ) : Op n := (1-t) • A + t • B

omit [NeZero n] in
theorem pairSegment_cont (A B : Op n) : Continuous (pairSegment A B) :=
  ((continuous_const.sub continuous_id).smul continuous_const).add
    (continuous_id.smul continuous_const)

theorem pairSegment_shape (hd : pairShape D) (hz : pairShape Z) (t : ℝ) :
    pairShape (pairSegment D Z t) :=
  (hd.scale (1-t)).add (hz.scale t)

omit [NeZero n] in
theorem pairSegment_start (A B : Op n) : pairSegment A B 0 = A := by
  simp [pairSegment]

omit [NeZero n] in
theorem pairSegment_end (A B : Op n) : pairSegment A B 1 = B := by
  simp [pairSegment]

theorem gaugedPair_cont {F G : ℝ → Op n} (hf : Continuous F) (hg : Continuous G) :
    Continuous (fun t => gaugedPair (F t) (G t)) :=
  pairTrace_continuous (slotOrder n) (slotCount_pos n) charge hf hg

theorem gaugedPair_corner (r : ActualU1FiniteRegulator) :
    0 < gaugedPair (1 : Op r.geometry.n) 1 := by
  have h := pairShape_one r.geometry.n
  have hz := pairSegment_shape (pairShape_zero r.geometry.n) h
  have hp := positive_end
    (gaugedPair_cont (continuous_const (y := (1 : Op r.geometry.n))) (pairSegment_cont 0 1))
    (fun t => h.real_trace (hz t)) (by rw [pairSegment_start,gaugedPair_unit r]; exact one_pos)
    (fun t => h.trace_ne (hz t) (pairInjective_left _))
  rwa [pairSegment_end] at hp

theorem gaugedPair_edge (r : ActualU1FiniteRegulator) {A : Op r.geometry.n}
    (ha : pairShape A) : 0 < gaugedPair A 1 := by
  have h := pairShape_one r.geometry.n
  have hd := pairSegment_shape h ha
  have hp := positive_end
    (gaugedPair_cont (pairSegment_cont 1 A) (continuous_const (y := 1)))
    (fun t => (hd t).real_trace h) (by rw [pairSegment_start]; exact gaugedPair_corner r)
    (fun t => (hd t).trace_ne h (pairInjective_right _))
  rwa [pairSegment_end] at hp

theorem actual_gaugedPair_nonneg {r : ActualU1FiniteRegulator}
    {U : r.gaugeConfig} (hu : originalActive r U)
    {W : Op r.geometry.n} (hw : pairShape W) (hz : realCone W) :
    0 ≤ gaugedPair (r.actualD U) W := by
  have h := original_pairShape hu
  have hs := pairSegment_shape (pairShape_one _) hw
  have hf : Continuous (fun _ : ℝ => r.actualD U) := continuous_const
  have hp := nonnegative_end
    (gaugedPair_cont hf (pairSegment_cont 1 W))
    (fun t => h.real_trace (hs t)) (by rw [pairSegment_start]; exact gaugedPair_edge r h)
    (fun t ht he => h.trace_ne (hs t)
      (fun _ hh => (original_realColumnSplit hu).no_kernel (hz.interior ht he) hh))
  rwa [pairSegment_end] at hp

end XuGap

#print axioms XuGap.pairSegment_cont
#print axioms XuGap.pairSegment_shape
#print axioms XuGap.pairSegment_start
#print axioms XuGap.pairSegment_end
#print axioms XuGap.gaugedPair_cont
#print axioms XuGap.gaugedPair_corner
#print axioms XuGap.gaugedPair_edge
#print axioms XuGap.actual_gaugedPair_nonneg
