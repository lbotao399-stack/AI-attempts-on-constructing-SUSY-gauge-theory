import ChargeLimit.HeatFactors
import ChargeLimit.HeatSchedule

/-! A common smaller split identifies the mixed regularizations on
the original carrier. No argument interchanges two field operators. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {K : Flow E} {n : ℕ} {e s : ℝ} {z : ComplexPoints (n+1)}

variable {k : ℕ} {V : Ends K} [CompleteSpace E]

namespace Rows
variable (A : Rows K)

lemma unequal_chain (l : Fin (n+1) → Paper.Field) {r t : Times (n+1)}
    (h : Spaced r t) (he : Scale e) (hr : ∀ i, Scale (r i)) (hu : ∀ i, e < r i)
    (x : Points (n+1)) :
    factors (fun i => (A (l i)).lifted (r i) (x i)) =
      K.move (r 0-e) (x 0) * A.chain e l (fun i => front (t i) (x i)) *
        K.move (r (Fin.last n)-e) (-(x (Fin.last n))) := by
  induction n with
  | zero =>
    rw [factors_cons,(A (l 0)).lifted_split (hr 0) he.1 (hu 0),chain]
    simp only [factors,List.ofFn_zero,List.prod_nil,mul_one]
    rfl
  | succ n ih =>
    have hg : K.act (gap e (front (t 0) (x 0)) (front (t (Fin.succ 0)) (x (Fin.succ 0)))) =
        K.move (r 0-e) (-(x 0)) * K.move (r (Fin.succ 0)-e) (x (Fin.succ 0)) := by
      rw [front_gap h.first,K.join _ (front_mem (sub_pos.mpr (hu 0)) _)
        _ (front_mem (sub_pos.mpr (hu (Fin.succ 0))) _)]
      rfl
    rw [factors_cons,(A (l 0)).lifted_split (hr 0) he.1 (hu 0),Flow.dress,
      ih (fun i => l i.succ) h.tail (fun i => hr i.succ) (fun i => hu i.succ)
        (fun i => x i.succ),chain,hg]
    simp only [mul_assoc]
    rfl

lemma pointwise (hv : V.Fixed) (l : Fin k → Paper.Field) {r : Times k}
    (hr : ∀ i, Scale (r i)) (x : Points k) :
    V.read (factors (fun i => (A (l i)).lifted (r i) (x i))) =
      A.kernel V l (clockPoint r + realAxis (WithLp.toLp 2 x)) := by
  cases k with
  | zero => simp [factors,kernel,V.one]
  | succ n =>
    obtain ⟨e,he,hu⟩ := common_split hr
    have hh := dates_spaced r
    rw [A.unequal_chain l hh he hr hu x]
    exact (hv _ (front_mem (sub_pos.mpr (hu 0)) _) _
      (front_mem (sub_pos.mpr (hu (Fin.last n))) _) _).trans
        (A.evaluate V l (hh.fits he hu x)).symm

theorem regular_read (hv : V.Fixed) (l : Fin k → Paper.Field) {r : Times k}
    (hr : ∀ i, Scale (r i)) (f : Fin k → Test) :
    V.read (factors (fun i => (A (l i)).regular (r i) (f i))) =
      ∫ x : Points k, packet f x * A.kernel V l (clockPoint r + realAxis (WithLp.toLp 2 x)) := by
  let M := fun i x => f i x • (A (l i)).lifted (r i) x
  have hi (i) : Integrable (M i) := (A (l i)).regular_integrable (hr i).1 _
  obtain ⟨hu,he⟩ := factors_integral M hi
  change V.read (factors (fun i => ∫ x, M i x)) = _
  rw [← he,← V.read.integral_comp_comm hu]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only [M]
  rw [factors_scalar (fun i => f i (x i)) (fun i => (A (l i)).lifted (r i) (x i)),
    map_smul,smul_eq_mul,A.pointwise hv l hr]
  rfl

end Rows
end ChargeLimit.Heat
