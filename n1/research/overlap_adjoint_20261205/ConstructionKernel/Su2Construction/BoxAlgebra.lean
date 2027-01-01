import Su2Construction.BoxBridge
import Su2Construction.TestProducts

/-! The comparison extends to linear combinations and ordered products
with the same integer labels, including all fermion degrees. -/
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


theorem cylinder.constant (z : ℂ) : cylinder d (fun _ _ => z) :=
  fun _ _ _ _ _ _ _ => rfl

theorem cylinder.mono (h : cylinder d a) (hd : d ≤ b) : cylinder b a :=
  fun r s hr hs U V e => h r s (by omega) (by omega) U V (e.mono hd)

theorem cylinder.add (h : cylinder d a) (g : cylinder d c) : cylinder d (a+c) := by
  intro r s hr hs U V e
  exact congrArg₂ (· + ·) (h r s hr hs U V e) (g r s hr hs U V e)

theorem cylinder.mul (h : cylinder d a) (g : cylinder d c) : cylinder d (a*c) := by
  intro r s hr hs U V e
  exact congrArg₂ (· * ·) (h r s hr hs U V e) (g r s hr hs U V e)

theorem cylinder.conj (h : cylinder d a) : cylinder d (fun r U => star (a r U)) :=
  fun r s hr hs U V e => congrArg star (h r s hr hs U V e)

theorem boxVector.mono (h : boxVector d u) (hd : d ≤ b) : boxVector b u := by
  induction h with
  | basis i hi => exact .basis i (hi.mono hd)
  | zero => exact .zero
  | add _ _ hf hg => exact hf.add hg
  | smul hc _ hv => exact boxVector.smul (hc.mono hd) hv

theorem boxVector.const_smul (h : boxVector d u) (z : ℂ) : boxVector d (z • u) :=
  boxVector.smul (cylinder.constant z) h

theorem boxVector.neg (h : boxVector d u) : boxVector d (-u) := by
  simpa using h.const_smul (-1)

theorem boxVector.sub (h : boxVector d u) (g : boxVector d v) : boxVector d (u-v) := by
  rw [sub_eq_add_neg]
  exact h.add g.neg

theorem boxVector.sum {I : Type} (S : Finset I) (f : I → BoxVector)
    (h : ∀ i ∈ S, boxVector d (f i)) : boxVector d (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem boxTest.mono (h : boxTest d X) (hd : d ≤ b) : boxTest b X := by
  induction h with
  | zero => exact .zero
  | add _ _ hx hy => exact hx.add hy
  | word c f hc hf => exact .word c f (hc.mono hd) (fun j => (hf j).mono hd)

theorem boxTest.mul_word {k : ℕ} (h : boxTest d X) (f : Fin k → BoxVector)
    (hc : cylinder d c) (hf : ∀ i, boxVector d (f i)) :
    boxTest d (X * (fun r => insertion r (c r) (fun U i => f i r U))) := by
  induction h with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ hx hy => rw [add_mul]; exact hx.add hy
  | @word j a v ha hv =>
    have ht : ∀ i, boxVector d (Fin.append v f i) := by
      intro i
      cases i using Fin.addCases with
      | left i => rw [Fin.append_left]; exact hv i
      | right i => rw [Fin.append_right]; exact hf i
    convert boxTest.word (a*c) (Fin.append v f) (ha.mul hc) ht using 1
    funext r U
    have he : (fun i => Fin.append v f i r U) =
        Fin.append (fun i => v i r U) (fun i => f i r U) := by
      funext i
      cases i using Fin.addCases <;> simp
    simp only [insertion,Pi.mul_apply,he,blade_append,smul_mul_assoc,mul_smul_comm,smul_smul]
    rw [mul_comm (c r U)]

theorem boxTest.mul (h : boxTest d X) (g : boxTest d Y) : boxTest d (X*Y) := by
  induction g with
  | zero => rw [mul_zero]; exact .zero
  | add _ _ hx hy => rw [mul_add]; exact hx.add hy
  | word _ f hc hf => exact h.mul_word f hc hf

theorem boxTest.smul (h : boxTest d X) (z : ℂ) : boxTest d (z • X) := by
  induction h with
  | zero => rw [smul_zero]; exact .zero
  | add _ _ hx hy => rw [smul_add]; exact hx.add hy
  | word c v hc hv =>
    convert boxTest.word ((fun _ _ => z : BoxScalar)*c) v ((cylinder.constant _).mul hc) hv using 1
    funext r U
    simp only [Pi.smul_apply,insertion,smul_smul,Pi.mul_apply]

theorem boxTest.sub (h : boxTest d X) (g : boxTest d Y) : boxTest d (X-Y) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (g.smul (-1))

theorem boxTest.sum {I : Type} (S : Finset I) (f : I → BoxTest)
    (h : ∀ i ∈ S, boxTest d (f i)) : boxTest d (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

end XuGap.Su2Construction
end
