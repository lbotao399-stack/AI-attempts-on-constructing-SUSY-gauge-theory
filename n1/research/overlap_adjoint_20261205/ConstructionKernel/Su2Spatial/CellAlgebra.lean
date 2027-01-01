import Su2Spatial.CellLaw

/-! Finite ordered polynomials form an algebra without exchanging any pair of Grassmann factors. -/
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

theorem cellTest.mono (h : cellTest d P) (hd : d ≤ b) : cellTest b P := by
  induction h with
  | zero => exact .zero
  | add _ _ hx hy => exact hx.add hy
  | word c x hc hb hx => exact .word c x (hc.mono hd) hb (fun j => (hx j).mono hd)

theorem cellTest.mul_word (h : cellTest b P) (x : Fin k → CoverSlot)
    (hc : cellCylinder b c) (hb : boundedBorel c) (hx : ∀ i, inCell b (x i).1) :
    cellTest b (P * localWord c x) := by
  induction h with
  | zero => rw [zero_mul]; exact .zero
  | add _ _ hu hv => rw [add_mul]; exact hu.add hv
  | @word j a v ha ba hv =>
    have ht : ∀ i, inCell b (Fin.append v x i).1 := by
      intro i
      cases i using Fin.addCases with
      | left i => rw [Fin.append_left]; exact hv i
      | right i => rw [Fin.append_right]; exact hx i
    convert cellTest.word (a*c) (Fin.append v x) (ha.mul hc) (ba.mul hb) ht using 1
    funext r U
    have he : (fun i => boxRow r.geometry.n (Fin.append v x i)) =
        Fin.append (fun i => boxRow r.geometry.n (v i)) (fun i => boxRow r.geometry.n (x i)) := by
      funext i
      cases i using Fin.addCases <;> simp
    simp only [localWord,insertion,Pi.mul_apply,he,blade_append,smul_mul_assoc,mul_smul_comm,smul_smul]
    rw [mul_comm (c r U)]

theorem cellTest.mul (h : cellTest b P) (g : cellTest b Q) : cellTest b (P*Q) := by
  induction g with
  | zero => rw [mul_zero]; exact .zero
  | add _ _ hu hv => rw [mul_add]; exact hu.add hv
  | word _ x hc hb hx => exact h.mul_word x hc hb hx

theorem cellTest.smul (h : cellTest b P) (z : ℂ) : cellTest b (z • P) := by
  induction h with
  | zero => rw [smul_zero]; exact .zero
  | add _ _ hx hy => rw [smul_add]; exact hx.add hy
  | word c x hc hb hx =>
    convert cellTest.word ((fun _ _ => z : BoxScalar)*c) x ((cellCylinder.constant _).mul hc)
      ((boundedBorel.const z).mul hb) hx using 1
    funext r U
    simp only [localWord,Pi.smul_apply,insertion,smul_smul,Pi.mul_apply]

theorem cellTest.sub (h : cellTest b P) (g : cellTest b Q) : cellTest b (P-Q) := by
  simpa only [neg_one_smul,sub_eq_add_neg] using h.add (g.smul (-1))

theorem cellTest.sum {I : Type} (S : Finset I) (f : I → BoxTest)
    (h : ∀ i ∈ S, cellTest b (f i)) : cellTest b (∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact .zero
  | @insert i S hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem cellTest.unit : cellTest b 1 := by
  convert cellTest.word (b:=b) (fun _ _ => 1) (fun j : Fin 0 => Fin.elim0 j)
    (cellCylinder.constant 1) (boundedBorel.const 1) (fun j => Fin.elim0 j) using 1
  funext r U
  simp only [localWord,insertion,blade_nil,one_smul,Pi.one_apply]

end Thermal.Su2Construction
end
