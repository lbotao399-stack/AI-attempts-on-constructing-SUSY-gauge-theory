import ChargeLimit.AffinePacket
import ChargeLimit.DoubleSlice
import ChargeLimit.ReflectionForm
import ChargeLimit.EuclideanPair

/-! Slot placement around one common reflection plane. The right
word starts just below zero, independently of the left word's
length. This is essential for testing whole finite Gram matrices. -/
noncomputable section
open Paper Complex
namespace ChargeLimit.Reflection
open Ordered Physical Tubes
variable {ε R c : ℝ} {p i j m n k : ℕ} {f : Test}

structure Within (R : ℝ) (f : Test) : Prop where
  compact : HasCompactSupport (⇑f)
  bound : ∀ x ∈ tsupport f, ‖x‖ ≤ R

def Inside (R : ℝ) (u : Word) := ∀ e ∈ u, Within R e.2

lemma Within.mirror (hf : Within R f) : Within R (ChargeLimit.mirror f) :=
  ⟨by simpa only [HasCompactSupport,mirror_support] using hf.compact,
    by rw [mirror_support]; exact hf.bound⟩

lemma Inside.get {u : Word} (hu : Inside R u) (i : Fin u.length) : Within R (u.get i).2 :=
  hu _ (List.get_mem u i)

lemma packet_box {g : Fin k → Test} (hR : 0 ≤ R) (hg : ∀ i, Within R (g i)) :
    Box (packet g) R := by
  refine ⟨hR,fun x hx => ?_⟩
  exact (pi_norm_le_iff_of_nonneg hR).mpr fun i => (hg i).bound (x i) (packet_support hx i)

def stamp (ε : ℝ) (p i : ℕ) : ℝ := ε * ((p:ℝ) - i - 1/2)
def slope (c : ℝ) (p m n i : ℕ) : ℝ := if i < p then -rate c m else rate c n

lemma slope_ne (hc : 0 < c) (p m n i : ℕ) : slope c p m n i ≠ 0 := by
  simp only [slope]
  split <;> simp [rate_ne hc]

lemma slope_chart (c : ℝ) (p m n i : ℕ) :
    selectTime c p i (node m) (node n) = slope c p m n i * I := by
  unfold selectTime slope
  split <;> simp [chart_node]

def slot (ε c : ℝ) (p m n i : ℕ) (f : Test) :=
  push (stamp ε p i) (slope c p m n i) f

lemma slot_bounds (he : 0 < ε) (hR : 0 ≤ R) (hf : Within R f)
    {y : X} (hy : y ∈ tsupport (slot ε (speed ε R) p m n i f)) :
    ε*((p:ℝ)-i-1) < y 3 ∧ y 3 < ε*((p:ℝ)-i) := by
  obtain ⟨x,hx,rfl⟩ := push_support _ (slope_ne (speed_pos he hR) p m n i) hf.compact hy
  have hx3 : |x 3| ≤ R := (Real.norm_eq_abs _).symm.le.trans
    ((PiLp.norm_apply_le x 3).trans (hf.bound x hx))
  have h := margin he hR p i (node m) (node n) hx3
  rw [slope_chart,mul_I_im,ofReal_re] at h
  rw [send_time,stamp]
  rcases abs_lt.mp h with ⟨h₁,h₂⟩
  constructor <;> linarith

lemma slot_order (he : 0 < ε) (hR : 0 ≤ R) (hij : i < j)
    {f g : Test} (hf : Within R f) (hg : Within R g)
    {x y : X} (hx : x ∈ tsupport (slot ε (speed ε R) p m n i f))
    (hy : y ∈ tsupport (slot ε (speed ε R) p m n j g)) : y 3 < x 3 := by
  have hij' : (i:ℝ) + 1 ≤ j := by exact_mod_cast (show i + 1 ≤ j from hij)
  apply (slot_bounds he hR hg hy).2.trans_le
  refine le_trans ?_ (slot_bounds he hR hf hx).1.le
  exact mul_le_mul_of_nonneg_left (by linarith) he.le

lemma slots_ordered {g : Fin k → Test} (he : 0 < ε) (hR : 0 ≤ R)
    (hg : ∀ i, Within R (g i)) (p m n : ℕ) :
    TimeOrdered (packetTest (fun i => slot ε (speed ε R) p m n i.val (g i))) := by
  refine ⟨packet_compact fun i =>
    push_compact _ (slope_ne (speed_pos he hR) p m n i.val) (hg i).compact,fun x hx i j hij => ?_⟩
  exact slot_order (i:=i.val) (j:=j.val) (p:=p) (m:=m) (n:=n) he hR hij (hg i) (hg j) (packet_support hx i) (packet_support hx j)

end ChargeLimit.Reflection
