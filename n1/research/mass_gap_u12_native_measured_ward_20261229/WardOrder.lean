import XuGap.WardPassage

/-! # Return from operator order to external left-source coefficients -/

noncomputable section
namespace XuGap.Measured

variable {I R E F : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    [AddCommGroup F] [Module R F]

theorem mark_degree (a : I → R) {u v : List I → E} (l : List I)
    (h : ∀ k : List I, k.length + 1 = l.length → u k = v k) :
    mark a u l = mark a v l := by
  induction l generalizing u v with
  | nil => rfl
  | cons i l ih =>
    rw [mark, mark, h l (by simp)]
    congr 1
    exact ih fun k hk => h (i :: k) (by simpa)

theorem mark_scale (a : I → R) (w : ℕ → R) (u : List I → E) (i : I) (l : List I) :
    mark a (fun k => w k.length • u k) (i :: l) = w l.length • mark a u (i :: l) := by
  rw [← mark_smul]
  apply mark_degree
  intro k hk
  have : k.length = l.length := by simpa using hk
  rw [this]

/-- The reversal signs are +,+,−,−,+,+,... . -/
def reversal (R : Type*) [CommRing R] : ℕ → R
  | 0 => 1
  | n + 1 => (-1 : R) ^ n * reversal R n

theorem reversal_step (n : ℕ) :
    (-1 : R) ^ (n + 1) * reversal R (n+1) = -reversal R n := by
  rw [reversal, pow_succ, mul_neg_one, neg_mul, ← mul_assoc, ← mul_pow, neg_mul_neg,
    one_mul, one_pow, one_mul]

variable (T : I → E →ₗ[R] E) (b : I → I → R)

/-- Coefficient with external letters on the left in the order supplied. -/
def measured (l : List I) : E →ₗ[R] E :=
  reversal R l.length • packet T b l

theorem measured_empty (x : E) : measured T b [] x = x := by
  simp only [measured, LinearMap.smul_apply, packet_empty, List.length_nil, reversal, one_smul]

theorem measured_pair (i j : I) (x : E) :
    measured T b [i,j] x = -(T i (T j x) + b i j • x) := by
  simp [measured, packet_two, reversal]

variable (a : I → R) (L : E →ₗ[R] E)

/-- The scalar commutator is negative in left-source order. -/
theorem measured_pass (h : ∀ i x, L (T i x) = a i • x - T i (L x))
    (l : List I) (x : E) :
    (-1 : R) ^ l.length • L (measured T b l x) =
      measured T b l (L x) - mark a (fun k => measured T b k x) l := by
  cases l with
  | nil => simp [measured_empty, mark]
  | cons i l =>
    simp only [measured, LinearMap.smul_apply, map_smul]
    rw [mark_scale, packet_pass T b a L h, grade_pow R, smul_add, smul_add,
      smul_smul ((-1 : R) ^ (i :: l).length), List.length_cons, reversal_step, neg_smul,
      smul_comm ((-1 : R) ^ (l.length + 1)) (reversal R (l.length + 1)),
      smul_smul ((-1 : R) ^ (l.length + 1)) ((-1 : R) ^ (l.length + 1)), ← mul_pow, neg_mul_neg, one_mul, one_pow, one_smul]
    abel

/-- The positive measured deletion formula after integration. -/
theorem measured_ward (h : ∀ i x, L (T i x) = a i • x - T i (L x))
    (ω : E →ₗ[R] F) (hw : ∀ x, ω (L x) = 0) (l : List I) (x : E) :
    ω (measured T b l (L x)) = mark a (fun k => ω (measured T b k x)) l := by
  have e := congrArg ω (measured_pass T b a L h l x)
  rw [map_smul, hw, smul_zero, map_sub, mark_map] at e
  exact sub_eq_zero.mp e.symm

#print axioms XuGap.Measured.mark_degree
#print axioms XuGap.Measured.mark_scale
#print axioms XuGap.Measured.reversal
#print axioms XuGap.Measured.reversal_step
#print axioms XuGap.Measured.measured
#print axioms XuGap.Measured.measured_empty
#print axioms XuGap.Measured.measured_pair
#print axioms XuGap.Measured.measured_pass
#print axioms XuGap.Measured.measured_ward

end XuGap.Measured
