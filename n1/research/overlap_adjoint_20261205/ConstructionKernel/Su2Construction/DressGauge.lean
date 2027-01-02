import Su2Construction.DressMap
import Su2Construction.InvariantAlgebra
import Su2Construction.BoxOverlap

/-! Covariance of both actual maps. Common locality of the finite
approximants is preserved under gauge-invariant linear combinations. -/
noncomputable section
open scoped Matrix Matrix.L2OpNorm BigOperators ComplexConjugate
open MeasureTheory Filter Topology
namespace XuGap.Su2Construction
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open ActualU1GaugeContinuityU01 ActualU1AdmittedPolarityU01 ActualU1SourceWellDefinedU01

set_option maxHeartbeats 900000
set_option maxRecDepth 4000

open OriginalMeasure WardGram
attribute [local instance] slot_nonzero
open OriginalMeasure.Occupied

variable {r : FixedRegulator} {μ : ℝ} {P Q : SourcePolynomial r} {s t : ℝ}

open Torus
variable {n k : ℕ} [NeZero n]

variable {d b l : ℕ} [NeZero l] {x y : CoverSite}

variable {a c : BoxScalar} {u v : BoxVector} {X Y : BoxTest}


open SeaRoots

theorem dressed_word (A : r.gaugeConfig → Op r.geometry.n) (c : r.gaugeConfig → ℂ)
    (f : r.gaugeConfig → Fin k → r.slots → ℂ) :
    dressSource r A (insertion r c f) = dressed r c f A := by
  funext U
  simp only [dressSource,dressed,insertion,map_smul,lift_blade,Matrix.vecMulLinear_apply]

theorem dressed_add (A : r.gaugeConfig → Op r.geometry.n) (P Q : SourcePolynomial r) :
    dressSource r A (P+Q) = dressSource r A P + dressSource r A Q := by
  funext U
  simp only [dressSource,Pi.add_apply,map_add]

theorem dressed_mul (A : r.gaugeConfig → Op r.geometry.n) (P Q : SourcePolynomial r) :
    dressSource r A (P*Q) = dressSource r A P * dressSource r A Q := by
  funext U
  simp only [dressSource,Pi.mul_apply,map_mul]

theorem dressed_zero (A : r.gaugeConfig → Op r.geometry.n) :
    dressSource r A 0 = 0 := by
  funext U
  simp only [dressSource,Pi.zero_apply,map_zero]

theorem turn_polynomial (g : Frames n) (U : Config n) (k : ℕ) :
    turn g (partialOverlap k U) = partialOverlap k (SeaRoots.gauge g U) := by
  have pow_turn (A : Op n) (j : ℕ) : turn g (A^j) = (turn g A)^j := by
    induction j with
    | zero => rw [pow_zero,pow_zero,turn_one]
    | succ j ih => rw [pow_succ,map_mul,ih,pow_succ]
  simp only [partialOverlap,slack,chir,map_smul,map_add,turn_one,map_mul,turn_spin,
    map_sum,pow_turn,map_sub,turn_wilson]

theorem invariantSource.dress {A : r.gaugeConfig → Op r.geometry.n} (h : invariantSource r P)
    (ha : ∀ g U, turn g (A U) = A (SeaRoots.gauge g U)) :
    invariantSource r (dressSource r A P) := by
  intro g U hu
  rw [dressSource,dressSource,h g U hu]
  have he : star (frame g) * A (SeaRoots.gauge g U) = A U * star (frame g) := by
    rw [← ha]
    change star (frame g) * (frame g * A U * star (frame g)) = _
    rw [← mul_assoc,← mul_assoc,cancel_left,one_mul]
  generalize P U = p
  induction p using ExteriorAlgebra.induction with
  | algebraMap => simp
  | ι v =>
    simp only [gaugeRow,ExteriorAlgebra.map_apply_ι,Matrix.vecMulLinear_apply,
      Matrix.vecMul_vecMul,he]
  | mul _ _ hp hq => rw [map_mul,map_mul,map_mul,map_mul,hp,hq]
  | add _ _ hp hq => rw [map_add,map_add,map_add,map_add,hp,hq]

theorem invariantSource.dressed_pair (h : invariantSource r P) (k : ℕ) :
    invariantSource r (dressSource r overlap P) ∧
    invariantSource r (dressSource r (partialOverlap k) P) :=
  ⟨h.dress turn_overlap,h.dress (fun g U => turn_polynomial g U k)⟩

theorem boxTest.dress (h : boxTest d X) {A : BoxMatrix} (ha : boxRange b A) :
    boxTest (d+b) (fun r => dressSource r (A r) (X r)) := by
  induction h with
  | zero =>
    simp only [Pi.zero_apply,dressed_zero]
    exact boxTest.zero
  | add _ _ hf hg =>
    simp only [Pi.add_apply,dressed_add]
    exact hf.add hg
  | word _ f hc hf =>
    simp only [dressed_word]
    exact box_dressed f hc hf ha

theorem boxTest.polynomial (h : boxTest d X) (k : ℕ) :
    boxTest (d+(1+2*k)) (fun r => dressSource r (partialOverlap k) (X r)) :=
  h.dress (boxRange.polynomial k)

end XuGap.Su2Construction
end
