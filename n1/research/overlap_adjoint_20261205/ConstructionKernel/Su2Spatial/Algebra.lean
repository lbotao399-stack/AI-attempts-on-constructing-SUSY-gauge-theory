import Su2Spatial.Local

/-! Ordered products and changes of spatial radius. -/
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

theorem localTest.mono (h : localTest d P) (hd : d ≤ b) : localTest b P := by
  induction h with
  | zero => exact .zero
  | add _ _ hx hy => exact hx.add hy
  | word c x hc hb hx => exact .word c x (hc.mono hd) hb (fun j => (hx j).mono hd)

theorem localTest.mul_word (h : localTest b P) (x : Fin k → CoverSlot)
    (hc : cylinder b c) (hb : boundedBorel c) (hx : ∀ i, inCube b (x i).1) :
    localTest b (P * localWord c x) := by
  induction h with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ hu hv => rw [add_mul]; exact hu.add hv
  | @word j a v ha ba hv =>
    have ht : ∀ i, inCube b (Fin.append v x i).1 := by
      intro i
      cases i using Fin.addCases with
      | left i => rw [Fin.append_left]; exact hv i
      | right i => rw [Fin.append_right]; exact hx i
    convert localTest.word (a*c) (Fin.append v x) (ha.mul hc) (ba.mul hb) ht using 1
    funext r U
    have he : (fun i => boxRow r.geometry.n (Fin.append v x i)) =
        Fin.append (fun i => boxRow r.geometry.n (v i)) (fun i => boxRow r.geometry.n (x i)) := by
      funext i
      cases i using Fin.addCases <;> simp
    simp only [localWord,insertion,Pi.mul_apply,he,blade_append,smul_mul_assoc,mul_smul_comm,smul_smul]
    rw [mul_comm (c r U)]

theorem localTest.mul (h : localTest b P) (g : localTest b Q) : localTest b (P*Q) := by
  induction g with
  | zero => rw [mul_zero]; exact .zero
  | add _ _ hu hv => rw [mul_add]; exact hu.add hv
  | word _ x hc hb hx => exact h.mul_word x hc hb hx

theorem localTest.smul (h : localTest b P) (z : ℂ) : localTest b (z • P) := by
  induction h with
  | zero => rw [smul_zero]; exact .zero
  | add _ _ hx hy => rw [smul_add]; exact hx.add hy
  | word c x hc hb hx =>
    convert localTest.word ((fun _ _ => z : BoxScalar)*c) x ((cylinder.constant _).mul hc)
      ((boundedBorel.const z).mul hb) hx using 1
    funext r U
    simp only [localWord,Pi.smul_apply,insertion,smul_smul,Pi.mul_apply]

theorem localTest.sub (h : localTest b P) (g : localTest b Q) : localTest b (P-Q) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (g.smul (-1))

theorem localTest.sum {I : Type} (S : Finset I) (f : I → BoxTest)
    (h : ∀ i ∈ S, localTest b (f i)) : localTest b (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem localTest.unit : localTest b 1 := by
  convert localTest.word (b:=b) (fun _ _ => 1) (fun j : Fin 0 => Fin.elim0 j)
    (cylinder.constant 1) (boundedBorel.const 1) (fun j => Fin.elim0 j) using 1
  funext r U
  simp only [localWord,insertion,blade_nil,one_smul,Pi.one_apply]

end Thermal.Su2Construction
end
