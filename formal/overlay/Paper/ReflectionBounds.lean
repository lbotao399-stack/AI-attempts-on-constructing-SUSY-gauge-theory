import Paper.ReflectionModes

/-! # An exact negative alternating mode for eight time holonomies -/
namespace Paper.ReflectionTest
open Box Real
noncomputable section

def diagonal : Box := row quarter quarter

def first : Box := row quarter.other.half quarter.other.other

def second : Box := row quarter.half quarter.other

def third : Box := row quarter.half.half quarter.half.other

def fourth : Box := row (whole 1) (whole 0)

theorem rows : diagonal.Holds (sample 0) ∧ first.Holds (sample 1) ∧
    second.Holds (sample 2) ∧ third.Holds (sample 3) ∧ fourth.Holds (sample 4) := by
  have h := Real.pi_pos
  have u : quarter.half.Holds (cos (π/8)) := by
    rw [show π/8 = π/4/2 by ring]
    exact holds_half quarter_cos (by linarith) (by linarith)
  have v : quarter.other.Holds (cos (3*π/8)) := by
    rw [show 3*π/8 = (π-π/4)/2 by ring]
    exact holds_other quarter_cos (by linarith) (by linarith)
  have p := holds_half u (by linarith) (by linarith)
  have q := holds_other u (by linarith) (by linarith)
  have s := holds_half v (by linarith) (by linarith)
  have t := holds_other v (by linarith) (by linarith)
  have z : (whole 1).Holds (cos 0) := by simpa using exact_whole 1
  have w : (whole 0).Holds (cos (π/2)) := by simpa using exact_whole 0
  unfold sample diagonal first second third fourth
  norm_num only [Nat.cast_ofNat, Nat.cast_zero]
  refine ⟨?_,?_,?_,?_,?_⟩
  · convert holds_row quarter_cos quarter_cos using 1; congr 2 <;> ring
  · convert holds_row s t using 1; congr 2 <;> ring
  · convert holds_row u v using 1; congr 2 <;> ring
  · convert holds_row p q using 1; congr 2 <;> ring
  · convert holds_row z w using 1; congr 2 <;> ring

/-- Integer comparisons in units of 10⁻¹⁴. -/
def enclosed (a : Box) (n : ℕ) : Prop := a.ok = true ∧
    n*scale < a.lo*10^14 ∧ a.hi*10^14 < (n+1)*scale

instance (a : Box) (n : ℕ) : Decidable (enclosed a n) := by
  unfold enclosed
  infer_instance

lemma bounds {a : Box} {x : ℝ} {n : ℕ} (h : a.Holds x) (e : enclosed a n) :
    (n:ℝ) < 10^14*x ∧ 10^14*x < n+1 := by
  obtain ⟨p,q⟩ := h e.1
  constructor
  · apply lt_of_mul_lt_mul_right _ rpos.le
    calc (n:ℝ)*scale < (a.lo:ℝ)*10^14 := by exact_mod_cast e.2.1
      _ ≤ x*scale*10^14 := mul_le_mul_of_nonneg_right p (by norm_num)
      _ = _ := by ring
  · apply lt_of_mul_lt_mul_right _ rpos.le
    calc (10:ℝ)^14*x*scale = x*scale*10^14 := by ring
      _ ≤ (a.hi:ℝ)*10^14 := mul_le_mul_of_nonneg_right q (by norm_num)
      _ < _ := by exact_mod_cast e.2.2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
theorem numerical : diagonal.ok = true ∧ 0 < diagonal.lo ∧
    enclosed (first / diagonal) 94993221837827 ∧
    enclosed (second / diagonal) 83651681805535 ∧
    enclosed (third / diagonal) 73322868782085 ∧
    enclosed (fourth / diagonal) 69328740659643 := by decide +kernel

theorem alternating : 0 < sample 0 ∧
    -76969115 < 10^14 * (1 - 2*(sample 1/sample 0) + 2*(sample 2/sample 0)
      - 2*(sample 3/sample 0) + sample 4/sample 0) ∧
    10^14 * (1 - 2*(sample 1/sample 0) + 2*(sample 2/sample 0)
      - 2*(sample 3/sample 0) + sample 4/sample 0) < -76969108 := by
  obtain ⟨d,u,v,w,t⟩ := rows
  obtain ⟨a,p,i,j,k,l⟩ := numerical
  have e := bounds (u.div d) i
  have f := bounds (v.div d) j
  have g := bounds (w.div d) k
  have h := bounds (t.div d) l
  refine ⟨?_,?_⟩
  · exact pos_of_mul_pos_left (lt_of_lt_of_le (by exact_mod_cast p) (d a).1) rpos.le
  norm_num at e f g h
  constructor <;> linarith only [e,f,g,h]

end
end Paper.ReflectionTest
