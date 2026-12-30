import SectorGap.AxisDefect
import SectorGap.AxisWard
import SectorGap.AxisDer
import SectorGap.AxisRates

/-!
# The mixed entry has zero leading coefficient

The difference between the transformed and untransformed current is
chiral. Its pair with the scalar has zero derivative in the second
slot. Charge invariance makes this pair exactly −2 times the original
mixed entry. This proves constancy, which is enough at the given scale.
-/

noncomputable section
open scoped Topology
open Filter MeasureTheory GoT LatticeGap

namespace SectorGap.AxisTest

open Point LatticeDag LatticeDag.FieldNodes LatticeDag.Xi LatticeDag.Charges

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture} {B : Built S G o M}

theorem charge_difference (B : Built S G o M) (cl : Clauses M.T (kernelOf G M B.onto))
    {ch : Module.End ℂ M.T.L} (C : Ring.ChargeSymmetry M.T ch)
    (W : M.T.L) {d : ℝ} (hd : 0 < d) :
    entry (kernelOf G M B.onto) d M.T.φ (ch W - W) =
      -(2 : ℂ) * entry (kernelOf G M B.onto) d M.T.φ W := by
  let K := kernelOf G M B.onto
  have e : (fun j => ch (![M.T.φ,W] j)) = ![ch M.T.φ,ch W] := by
    funext j
    fin_cases j <;> rfl
  have h := Xi.symmetric (fun _ => cl) B ch (fun V => C.rot _ V) C.invariant (apart hd) ![M.T.φ,W]
  rw [e,C.φ] at h
  change entry K d (-M.T.φ) (ch W) = entry K d M.T.φ W at h
  rw [neg_left] at h
  have f (X : M.T.L) : Function.update ![M.T.φ,W] 1 X = ![M.T.φ,X] := by
    funext j
    fin_cases j <;> rfl
  have add : entry K d M.T.φ (ch W + -W) =
      entry K d M.T.φ (ch W) + entry K d M.T.φ (-W) := by
    simpa only [f, entry] using (K 2 (axis 0 d)).map_update_add ![M.T.φ,W] 1 (ch W) (-W)
  rw [sub_eq_add_neg, add, neg_right, ← h]
  ring

theorem cross_vanish (B : Built S G o M) (cl : Clauses M.T (kernelOf G M B.onto))
    (ca : ChargeActionT M.T) (l : ChiralLabelsT M.T)
    (la : LabelAlgebraT M.T) (a0 : (M.T.a : ℂ) ≠ 0) (v : CurrentVariationsT M.T)
    {ch : Module.End ℂ M.T.L} (c : Ring.ChargeSymmetry M.T ch)
    (h : ∀ μ α, ch (M.T.Jb μ α) = Complex.I • M.T.Jb μ α) (μ : Fin 4) :
    Rate (kernelOf G M B.onto) 0 2 M.T.φ (M.T.R μ) 0 := by
  let X := ch (M.T.R μ) - M.T.R μ
  have w := ward_der ca l la a0 (defect_chiral v c h μ) 0
  have kill (d : ℝ) (hd : 0 < d) :
      entry (kernelOf G M B.onto) d M.T.φ (M.T.der 0 X) = 0 := by
    rw [entry, ← lift_value B hd]
    exact continues_unique_euclid (lift_cont B 2 _) w (axis_order hd)
  obtain ⟨z,hz⟩ := constant_entry cl _ _ kill
  apply vanishing (c := z / -2)
  intro d hd
  rw [eq_div_iff (by norm_num : (-2 : ℂ) ≠ 0), mul_comm, ← charge_difference B cl c _ hd]
  exact hz d hd

end SectorGap.AxisTest

#print axioms SectorGap.AxisTest.charge_difference
#print axioms SectorGap.AxisTest.cross_vanish
