import ChargeLimit.HeatProfiles
import ChargeLimit.FiniteRegular
import ChargeLimit.ChamberData

/-! One reading on a separated product. It uses the original
spatially smeared forms and a single heat split for the entire test.
The clock integral is absolutely convergent at every order. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Heat
open Ordered Tubes
open scoped InnerProductSpace
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

variable {K : Flow E} {n : ℕ} {e s : ℝ} {z : ComplexPoints (n+1)}

variable {k : ℕ} {f : Fin k → Test}

lemma product_support (i : Fin k) :
    tsupport (packetTest f) ⊆ {x | x i ∈ tsupport (f i)} := by
  apply closure_minimal _ ((isClosed_tsupport _).preimage (continuous_apply i))
  intro x hx
  change (∏ j, f j (x j)) ≠ 0 at hx
  exact subset_tsupport _ (Finset.prod_ne_zero_iff.mp hx i (Finset.mem_univ i))

lemma Apart.ordered (h : Apart e f) (hc : ∀ i, HasCompactSupport (⇑(f i))) :
    TimeOrdered (packetTest f) := by
  refine ⟨packet_compact hc,fun x hx i j hij => ?_⟩
  exact sub_pos.mp ((add_pos h.1.1 h.1.1).trans (h.2 x (fun a => product_support a hx) i j hij))

lemma integrable_split {g : Points k → ℂ} (hi : Integrable g) :
    Integrable fun t : Times k => ∫ a : Places k, g (configuration t a) := by
  have hp := (turn_preserves k).symm (turn k)
  have hu := (hp.integrable_comp_emb (turn k).symm.measurableEmbedding).mpr hi
  simpa only [Function.comp_apply,turn_configuration] using hu.integral_prod_left

namespace Rows
variable (A : Rows K) (V : Ends K)

def clockRead (e : ℝ) : {k : ℕ} → (Fin k → Paper.Field) → (Fin k → Test) → Times k → ℂ
  | 0, _, _, _ => 1
  | _+1, l, f, t => factor l * V.read (timed K e t
      (fun i => (A (l i)).read e (atDate (f i) (t i))))

def data : Data where
  get l f := project l (A.kernel V l) f

variable [CompleteSpace E]

theorem provides (l : Fin k → Paper.Field) : Provides (A.data V) l (A.kernel V l) := by
  obtain ⟨_,_,hb⟩ := A.kernel_bound V l
  exact ⟨hb.analytic,fun _ _ => rfl⟩

theorem localLinear : LocalLinear (A.data V) := by
  intro k l n
  have hc : ContinuousOn (fun x => factor l * A.kernel V l (Paper.euclidean x)) (panel k n) :=
    continuousOn_const.mul ((A.provides V l).1.continuousOn.comp euclidean_cont.continuousOn
      (fun x hx => (chamber_iff x).mp (panel_inside k n hx)))
  obtain ⟨F,hF⟩ := local_form _ hc
  refine ⟨F,fun f => ?_⟩
  rw [← hF]
  simp only [data,project,mul_assoc]

variable {V}

theorem clock_value (hv : V.Fixed) (l : Fin k → Paper.Field)
    (hc : ∀ i, HasCompactSupport (⇑(f i))) (h : Apart e f) (t : Times k) :
    A.clockRead V e l f t =
      ∫ a : Places k, packet f (configuration t a) * factor l *
        A.kernel V l (Paper.euclidean (configuration t a)) := by
  cases k with
  | zero =>
    rw [Measure.volume_pi_eq_dirac (α:=fun _ : Fin 0 => Three) 0,integral_dirac]
    simp [clockRead,packet,kernel,factor]
  | succ n =>
    rw [clockRead,A.spatial_integral V l h.1 t (fun i => atDate_compact (hc i) (t i)),
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    dsimp only
    have he : (∏ i, atDate (f i) (t i) (a i)) = packet f (configuration t a) :=
      Finset.prod_congr rfl (fun i _ => atDate_apply (hc i) _ _)
    rw [he,← mul_assoc,mul_comm (factor l)]
    by_cases ha : packet f (configuration t a) = 0
    · rw [ha,zero_mul,zero_mul,zero_mul]
    rw [A.euclidean_value hv l (h.dates ha) a]

theorem clock_integral (hv : V.Fixed) (l : Fin k → Paper.Field)
    (hc : ∀ i, HasCompactSupport (⇑(f i))) (h : Apart e f) :
    Integrable (A.clockRead V e l f) ∧
      (A.data V).get l (packetTest f) = ∫ t, A.clockRead V e l f t := by
  have hi := project_integrable (A.provides V l) (h.ordered hc)
  rw [funext (A.clock_value hv l hc h)]
  exact ⟨integrable_split hi,integral_split hi⟩

end Rows
end ChargeLimit.Heat
