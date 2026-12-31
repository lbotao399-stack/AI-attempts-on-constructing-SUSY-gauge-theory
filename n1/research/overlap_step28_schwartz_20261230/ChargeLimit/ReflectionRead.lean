import ChargeLimit.ReflectionSlots
import ChargeLimit.DoubleDeform
import ChargeLimit.TubeStationary
import ChargeLimit.EnvelopeBoundary

/-! Every interior grid entry of the deformed kernel is a literal
ordered Euclidean reading. Moving the center by an arity-dependent
amount is legitimate by the zero-frequency multiplier identity. -/
noncomputable section
open Paper Filter Complex MeasureTheory
namespace ChargeLimit.Reflection
open Physical Ordered Tubes Reconstruction
variable {k : ℕ} {ε R : ℝ} {D : Data} {f : Fin k → Test}

def place (ε c : ℝ) (p m n : ℕ) : Points k → Points k :=
  sendAll (fun i => stamp ε p i.val) (fun i => slope c p m n i.val)

lemma split_node (ε R : ℝ) (p m n : ℕ) (x : Points k) (i : Fin k) (μ : Fin 4) :
    splitPath ε R p (node m) (node n) x i μ =
    Paper.euclidean (place ε (speed ε R) p m n x) i μ -
      if μ = 3 then (ε * ((k:ℝ)-p+1/2) : ℝ) * I else 0 := by
  by_cases h : μ = 3
  · simp only [splitPath,h,if_true,slope_chart,Paper.euclidean,place,sendAll,send_time,
      stamp,Ordered.tick]
    push_cast
    ring
  simp [splitPath,h,Paper.euclidean,place,sendAll,send,shift,dilateTime]

lemma sample_extension (h : Envelope D) (l : Fin k → Paper.Field)
    (he : 0 < ε) (hR : 0 ≤ R) (p m n : ℕ) {x : Points k} (hx : ‖x‖ ≤ R) :
    D.extension l (splitPath ε R p (node m) (node n) x) =
    D.extension l (Paper.euclidean (place ε (speed ε R) p m n x)) := by
  have ht := split_inside he hR p (node m) (node n) hx
  refine stationary h l ?_ ht _ (split_node ε R p m n x)
  intro i j hij
  have hd := ht i j hij
  simp only [split_node,sub_sub_sub_cancel_right] at hd
  exact hd

theorem project_packet (h : Ordered.Regular D) (l : Fin k → Paper.Field)
    (hf : TimeOrdered (packetTest f)) :
    (∫ y, packet f y * D.extension l (Paper.euclidean y)) = D.get l (packetTest f) / factor l := by
  rw [eq_div_iff (factor_ne l),(h.provides l).2 _ hf,Ordered.project,← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with y
  change packet f y * _ * _ = packet f y * _ * _
  ring

theorem amplitude_node (h : Envelope D) (l : Fin k → Paper.Field)
    (he : 0 < ε) (hR : 0 ≤ R) (hg : ∀ i, Within R (f i)) (p m n : ℕ) :
    amplitude D l (packet f) ε R p (node m) (node n) =
    D.get l (packetTest (fun i => slot ε (speed ε R) p m n i.val (f i))) / factor l := by
  rw [← project_packet h.regular _ (slots_ordered he hR hg p m n)]
  have hr (i : Fin k) := slope_ne (speed_pos he hR) p m n i.val
  refine Eq.trans ?_ (integral_push (fun i : Fin k => stamp ε p i.val)
    (r:=fun i => slope (speed ε R) p m n i.val) hr f
    (fun y => D.extension l (Paper.euclidean y))).symm
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport (packet f)
  · rw [sample_extension h l he hR p m n ((packet_box hR hg).contains x hx)]
    rfl
  rw [image_eq_zero_of_notMem_tsupport hx,zero_mul,zero_mul]

end ChargeLimit.Reflection
