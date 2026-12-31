import ChargeLimit.SweepProjection
import ChargeLimit.MatrixContinuity

/-! A single order and integer constant suffice for each ordered
label list, including the empty list. They are consequences of the
pointwise projected row bounds. -/
noncomputable section
open Paper SchwartzKernel
namespace ChargeLimit
open Physical Ordered GNS GNS.Realization Vacua
variable {k : ℕ} {T : QuantumTheory} {W : SectorBase T}

def GNS.rowCost (M d : ℕ) (f : Fin k → Test) : ℝ := (M:ℝ) * ∏ i, sn d (f i)

lemma GNS.rowCost_nonneg (M d : ℕ) (f : Fin k → Test) : 0 ≤ rowCost M d f :=
  mul_nonneg (Nat.cast_nonneg _) (Finset.prod_nonneg fun _ _ => sn_nonneg _ _)

lemma GNS.rowCost_continuous (M d : ℕ) :
    Continuous (rowCost (k:=k) M d) :=
  continuous_const.mul (continuous_finsetProd _ fun i _ =>
    (continuous_sn d).comp (continuous_apply i))

lemma Vacua.Family.row_estimate (F : Family W) (l : Fin k → Paper.Field) :
    ∃ M d : ℕ, ∀ f : Fin k → Test, ‖F.apply (Tubes.tuple l f)‖ ≤ rowCost M d f := by
  have hs : Separate (fun f => F.apply (Tubes.tuple l f)) := by
    intro v i
    obtain ⟨a,b,he⟩ := Tubes.split_slot l v i
    simp only [he]
    exact ⟨⟨F.inserted a b (l i),F.continuous_apply a b (l i)⟩,rfl⟩
  obtain ⟨C,d,_,hb⟩ := hs.estimate
  obtain ⟨M,hM⟩ := exists_nat_ge C
  exact ⟨M,d,fun f => (hb f).trans (mul_le_mul_of_nonneg_right hM
    (Finset.prod_nonneg fun _ _ => sn_nonneg _ _))⟩

lemma Vacua.Family.row_bound (F : Family W) (w : Word) (p : T.domain) :
    ‖project W (reverseProduct T w p)‖ ≤ ‖F.apply w‖ * ‖(p:T.H)‖ := by
  have he : project W (reverseProduct T w p) = (F.apply w).adjoint p := by
    apply ext_inner_left ℂ
    intro x
    rw [project,(translations W).inner_P,← F.image w x p]
    exact (ContinuousLinearMap.adjoint_inner_right (F.apply w) x p).symm
  rw [he,← ContinuousLinearMap.adjoint.norm_map (F.apply w)]
  exact (F.apply w).adjoint.le_opNorm _

lemma Vacua.row_iff (W : SectorBase T) (w : Word) {C : ℝ} (hc : 0 ≤ C) (v : Formal) :
    fixedSquare (vacuumNumber (kinBase W)) (back w v) ≤
      C^2 * square (vacuumNumber (kinBase W)) v ↔
    ‖project W (reverseProduct T w (domainEval (kinBase W) v))‖ ≤
      C * ‖(domainEval (kinBase W) v:T.H)‖ := by
  rw [all_projections W,square_eval W,← mul_pow,
    sq_le_sq₀ (norm_nonneg _) (mul_nonneg hc (norm_nonneg _)),
    ← back_eval,domainEval_val,domainEval_val]

namespace GNS
variable {m : Word → ℂ}

lemma LocalMoments.word_model (h : LocalMoments m) :
    ∃ (T : QuantumTheory) (W : SectorBase T), WordCore W ∧ vacuumNumber (kinBase W) = m := by
  let Z : Data := ⟨fun _ _ => 0⟩
  let R := hilbert h.fields.positive
  let W := R.prior h.invariant Z h.fields
  exact ⟨_,W,R.canonical h.invariant Z h.fields,funext fun w => R.moment h.invariant Z _ w⟩

theorem LocalMoments.calibrate (h : LocalMoments m) (hb : VacuumBounds m)
    (l : Fin k → Paper.Field) :
    ∃ M d : ℕ, ∀ (f : Fin k → Test) (v : Formal),
      fixedSquare m (back (Tubes.tuple l f) v) ≤ (rowCost M d f)^2 * square m v := by
  obtain ⟨T,W,hw,he⟩ := h.word_model
  rw [← he] at hb ⊢
  obtain ⟨F⟩ := (family_iff W).mpr ((rows_iff W hw).mp hb)
  obtain ⟨M,d,hc⟩ := F.row_estimate l
  exact ⟨M,d,fun f v => (row_iff W _ (rowCost_nonneg M d f) v).mpr
    ((F.row_bound _ _).trans (mul_le_mul_of_nonneg_right (hc f) (norm_nonneg _)))⟩

end GNS
end ChargeLimit
