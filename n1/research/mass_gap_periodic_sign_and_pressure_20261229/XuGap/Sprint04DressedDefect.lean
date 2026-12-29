import XuGap.Sprint04MinorPressure

/-!
Transport a local defect through a common extensive quadratic dressing.
The orthogonal projections in the estimate are the original ones.
No locality of a dressed Gram inverse is assumed.
-/
noncomputable section
open scoped InnerProduct
open ContinuousLinearMap
namespace XuGap.Sprint04
variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  {W F C V G D K L R S : Op E}

/-- R is the resolvent of the evaluated quadratic at the specified endpoint. -/
structure Resolvent (C K R : Op E) : Prop where
  left : R * (1 + C * K) = 1
  right : (1 + C * K) * R = 1

def dressed (C K R : Op E) : Op E := (1 + K) * (R * C)

theorem Resolvent.lift_range (h : Transition W F C) (p : Resolvent C K R) :
    W * (R * C) = R * C := by
  have hr : R * C + C * K * (R * C) = C := by
    calc
      _ = (1 + C * K) * (R * C) := by rw [add_mul, one_mul]
      _ = C := by rw [← mul_assoc, p.right, one_mul]
  have he : R * C = C * (1 - K * (R * C)) := by
    rw [mul_sub, mul_one, ← mul_assoc, eq_sub_iff_add_eq]
    exact hr
  calc
    _ = W * (C * (1 - K * (R * C))) := congrArg (W * ·) he
    _ = _ := by rw [← mul_assoc, h.range, ← he]

theorem Resolvent.reads (h : Transition W F C) (p : Resolvent C K R) :
    F * dressed C K R = F := by
  have hf : F * (1 + K) = F * (1 + C * K) := by
    rw [mul_add F, mul_add F, ← mul_assoc F C, h.reads]
  rw [dressed, ← mul_assoc, hf, mul_assoc, ← mul_assoc (1 + C * K),
    p.right, one_mul, h.reads]

theorem dress_factors (h : Transition W F C) (K R : Op E) :
    dressed C K R * F = dressed C K R := by
  rw [dressed, mul_assoc, mul_assoc, h.factors]

theorem Resolvent.complement (p : Resolvent D L S) :
    (1 - dressed D L S) * (1 + L) = (1 + L) * S * (1 - D) := by
  have h : 1 - S * D * (1 + L) = S * (1 - D) := by
    calc
      _ = S * (1 + D * L) - S * D * (1 + L) := by rw [p.left]
      _ = _ := by
        rw [mul_add, mul_one, mul_add, mul_one, mul_assoc S D L, add_sub_add_right_eq_sub,
          mul_sub, mul_one]
  rw [sub_mul, one_mul, dressed, mul_assoc, mul_assoc S D]
  calc
    _ = (1 + L) * (1 - S * (D * (1 + L))) := by rw [mul_sub, mul_one]
    _ = _ := by rw [← mul_assoc S D, h, mul_assoc]

/-- In this orientation the singular factor on the right is neutral.
The last summand keeps the actual change of bra, even for nested tests. -/
theorem dressed_difference (h : Transition W F C) (k : Transition V G D)
    (p : Resolvent C K R) (q : Resolvent D L S) :
    dressed D L S - dressed C K R =
      ((1 + L) * S * (1 - D)) * (V - W) * (R * C) +
      (1 - dressed D L S) * (L - K) * (R * C) +
      dressed D L S * (G - F) * (1 - dressed C K R) := by
  let A := 1 - dressed D L S
  have hv : A * (1 + L) * V = 0 := by
    unfold A
    rw [q.complement, mul_assoc, sub_mul, one_mul, k.fixes, sub_self, mul_zero]
  have main : A * (1 + L) * (V - W) * (R * C) + A * (L - K) * (R * C) =
      dressed D L S * dressed C K R - dressed C K R := by
    rw [mul_sub _ V, hv, zero_sub, neg_mul, mul_assoc _ W, p.lift_range h,
      ← neg_mul, ← add_mul, ← mul_neg, ← mul_add]
    have e : -(1 + L) + (L - K) = -(1 + K) := by abel
    rw [e, mul_neg, neg_mul, mul_assoc]
    change -((1 - dressed D L S) * dressed C K R) = _
    rw [sub_mul, one_mul, neg_sub]
  have cap : dressed D L S * (G - F) * (1 - dressed C K R) =
      dressed D L S - dressed D L S * dressed C K R := by
    rw [mul_sub _ G, dress_factors k, sub_mul, mul_assoc _ F,
      mul_sub F, mul_one, p.reads h, sub_self, mul_zero, sub_zero, mul_sub, mul_one]
  rw [← q.complement, main, cap, add_comm, sub_add_sub_cancel]

variable [Fintype ι] (b : OrthonormalBasis ι ℂ E)

theorem columns_left {a l : ℝ} {A B : Op E} (hl : 0 ≤ l) (ha : ‖A‖ ≤ l)
    (hb : Columns b B a) : Columns b (A * B) (l * a) := by
  intro i
  exact (A.le_opNorm _).trans (mul_le_mul ha (hb i) (norm_nonneg _) hl)

variable [CompleteSpace E]

def dressCost (a l d m e r c : ℝ) : ℝ :=
  l * (1 + a) * d * r + (1 + l * a) * m * r + l * a * e * (1 + c)

theorem dressed_trace (h : Transition W F C) (k : Transition V G D)
    (p : Resolvent C K R) (q : Resolvent D L S)
    {a l d m e r c : ℝ} (ha : 0 ≤ a) (hl : 0 ≤ l) (hr : 0 ≤ r) (hc : 0 ≤ c)
    (hD : Columns b D a) (hL : ‖(1 + L) * S‖ ≤ l)
    (hJ : Columns b ((R * C)†) r) (hC : Columns b ((dressed C K R)†) c)
    (hW : LocalDefect b (V - W) d) (hK : LocalDefect b (L - K) m)
    (hF : LocalDefect b (G - F) e) :
    TraceBound (dressed D L S - dressed C K R) (dressCost a l d m e r c) := by
  have hD' : Columns b (dressed D L S) (l * a) := by
    rw [dressed, ← mul_assoc]
    exact columns_left b hl hL hD
  have hC' : Columns b ((1 - dressed C K R)†) (1 + c) := by
    rw [map_sub, show (1 : Op E)† = 1 from star_one _]
    exact columns_compl b hC
  have hL' := columns_left b hl hL (columns_compl b hD)
  rw [dressed_difference h k p q]
  exact ((trace_local b (by positivity) hr hL' hW hJ).add
    (trace_local b (by positivity) hr (columns_compl b hD') hK hJ)).add
      (trace_local b (by positivity) (by positivity) hD' hF hC')

end XuGap.Sprint04

#print axioms XuGap.Sprint04.Resolvent.lift_range
#print axioms XuGap.Sprint04.Resolvent.reads
#print axioms XuGap.Sprint04.dress_factors
#print axioms XuGap.Sprint04.Resolvent.complement
#print axioms XuGap.Sprint04.dressed_difference
#print axioms XuGap.Sprint04.columns_left
#print axioms XuGap.Sprint04.dressed_trace
