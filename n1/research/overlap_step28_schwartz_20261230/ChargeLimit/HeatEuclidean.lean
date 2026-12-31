import ChargeLimit.HeatChainIntegral

/-! The orientation is fixed by Paper.euclidean. Slot zero has
the largest Euclidean time. The displacement between neighboring
insertions is the later slot's position minus the earlier slot's. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {K : Flow E} {n : ℕ} {e s : ℝ} {z : ComplexPoints (n+1)}

open Complex
variable {t : Times (n+1)}

def Dates (e : ℝ) (t : Times (n+1)) :=
  Scale e ∧ ∀ i : Fin n, 0 < t i.castSucc - t i.succ - (e+e)

lemma Dates.tail {v : Times (n+1+1)} (h : Dates e v) : Dates e (fun i : Fin (n+1) => v i.succ) :=
  ⟨h.1,fun i => h.2 i.succ⟩

lemma locate_neg (a : Three) : locate (-a) = -locate a := by
  have hp : Physical.point (-a).ofLp = -Physical.point a.ofLp := by
    change Physical.point (-a.ofLp) = _
    rw [eq_neg_iff_add_eq_zero,← Physical.point_add,neg_add_cancel,Physical.point_zero]
  funext μ
  unfold locate
  rw [hp,PiLp.neg_apply,ofReal_neg,Pi.neg_apply]

lemma tick_sub (s t : ℝ) : tick (s-t) = tick s - tick t := by
  rw [eq_sub_iff_add_eq,← tick_add,sub_add_cancel]

def euclid (t : ℝ) (a : Three) := locate a - tick t

lemma euclid_slots (t : Times (n+1)) (x : Places (n+1)) (i : Fin (n+1)) :
    euclidean (configuration t x) i = euclid (t i) (x i) := by
  funext μ
  by_cases h : μ = 3
  · simp [Paper.euclidean,configuration,euclid,locate,tick,h,mul_comm]
  simp [Paper.euclidean,configuration,assemble,euclid,locate,tick,h,Physical.atTime]

lemma passage (e t u : ℝ) (a b : Three) :
    gap (e/2) (euclid t a) (euclid u b) =
      (tick (e/2) + locate (-a)) + tick (t-u-(e+e)) + (tick (e/2) + locate b) := by
  have he : tick (e/2) + tick (e/2) = tick e := by rw [← tick_add,add_halves]
  rw [gap,euclid,euclid,locate_neg,add_halves,tick_sub,tick_sub,tick_add e]
  linear_combination (norm := abel) -he

lemma Dates.fits (h : Dates e t) (x : Places (n+1)) :
    Fits (e/2) (euclidean (configuration t x)) := by
  refine ⟨h.1.half,fun i => ?_⟩
  rw [euclid_slots,euclid_slots,passage]
  exact future_add_mem (future_add_mem (spatial_future h.1.half.1 _) (tick_future (h.2 i)))
    (spatial_future h.1.half.1 _)

lemma Flow.passage (K : Flow E) {u v : ℝ} (he : 0 < e)
    (h : 0 < u-v-(e+e)) (a b : Three) :
    K.act (gap (e/2) (euclid u a) (euclid v b)) =
      K.spatial (e/2) (-a) * K.act (tick (u-v-(e+e))) * K.spatial (e/2) b := by
  have ha := spatial_future (half_pos he) (-a)
  have hb := spatial_future (half_pos he) b
  rw [Heat.passage,K.join _ (future_add_mem ha (tick_future h)) _ hb,
    K.join _ ha _ (tick_future h)]
  rfl

def Ends.Fixed (V : Ends K) : Prop := ∀ u ∈ future, ∀ v ∈ future, ∀ M,
  V.read (K.act u * M * K.act v) = V.read M

namespace Rows
variable (A : Rows K)

lemma point_chain (l : Fin (n+1) → Paper.Field) (h : Dates e t) (x : Places (n+1)) :
    timed K e t (fun i => (A (l i)).atPoint e (x i)) =
      K.spatial (e/2) (x 0) * A.chain (e/2) l (euclidean (configuration t x)) *
        K.spatial (e/2) (-(x (Fin.last n))) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [timed,chain,euclid_slots,euclid_slots,
      K.passage h.1.1 (show 0 < t 0 - t (Fin.succ 0) - (e+e) from h.2 0),
      ih (fun i => l i.succ) h.tail (fun i => x i.succ)]
    simp only [Smeared.atPoint,Flow.sand,mul_assoc]
    rfl

theorem euclidean_value [CompleteSpace E] {V : Ends K} (hv : V.Fixed)
    (l : Fin (n+1) → Paper.Field) (h : Dates e t) (x : Places (n+1)) :
    V.read (timed K e t (fun i => (A (l i)).atPoint e (x i))) =
      A.kernel V l (euclidean (configuration t x)) := by
  rw [A.evaluate V l (h.fits x),A.point_chain l h x]
  exact hv _ (spatial_future h.1.half.1 _) _ (spatial_future h.1.half.1 _) _

end Rows
end ChargeLimit.Heat
