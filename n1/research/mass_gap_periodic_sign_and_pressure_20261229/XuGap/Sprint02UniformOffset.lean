import XuGap.Sprint02OffsetWeight

/-!
The same slot weight works for all ages of the numerical reference.
The even mass is allowed exponential growth with age and is used once
per join. No uniform bound on the size of that mass is required.
-/

noncomputable section
namespace XuGap.Sprint02
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {L : ℕ} {q A B : ℝ}

def Row.Within (x : Row E) (q A : ℝ) : Prop :=
  Summable (x.weight q) ∧ (∑' i, x.weight q i) ≤ A

def Kernel.Within (K : Kernel L E) (q A : ℝ) : Prop :=
  Summable (K.weight q) ∧ (∑' i, K.weight q i) ≤ A

theorem Kernel.chain_weight {C H : Kernel L E} (hq : 1 ≤ q)
    (hc : C.Within q A) (hh : H.Within q B) (shift : Digit L → Site → Site)
    (hs : ∀ a z v, length₁ (shift a z + v) ≤ length₁ z + length₁ v) :
    (C.chain H shift).Within q (B*A) := by
  have hq0 : 0 ≤ q := by linarith
  have nh : 0 ≤ H.weight q := fun _ => mul_nonneg (pow_nonneg hq0 _) (norm_nonneg _)
  have nc : 0 ≤ C.weight q := fun _ => mul_nonneg (pow_nonneg hq0 _) (norm_nonneg _)
  have hp := hh.1.mul_of_nonneg hc.1 nh nc
  have hl : ∀ p, (C.chain H shift).weight q p ≤
      H.weight q (C.route H p).1 * C.weight q (C.route H p).2 := by
    intro p
    let i := (C.route H p).2
    let j := (C.route H p).1
    calc
      _ ≤ q ^ (length₁ (C.off i) + length₁ (H.off j)) * (‖H.op j‖ * ‖C.op i‖) :=
        mul_le_mul (pow_le_pow_right₀ hq (hs p.1 (C.off i) (H.off j)))
          ((H.op j).opNorm_comp_le (C.op i)) (norm_nonneg _) (pow_nonneg hq0 _)
      _ = _ := by unfold weight; dsimp only [i, j]; rw [pow_add]; ring
  have ht : Summable ((C.chain H shift).weight q) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (pow_nonneg hq0 _) (norm_nonneg _))
      hl (hp.comp_injective (C.route_injective H))
  refine ⟨ht, ?_⟩
  refine (Summable.tsum_le_tsum_of_inj (C.route H) (C.route_injective H)
    (fun p _ => mul_nonneg (nh p.1) (nc p.2)) hl ht hp).trans ?_
  rw [← hh.1.tsum_mul_tsum hc.1 hp]
  exact mul_le_mul hh.2 hc.2 (tsum_nonneg nc) ((tsum_nonneg nh).trans hh.2)

variable [NeZero L]

theorem joined_weight (o : Site) {C H U : Kernel L E} {D : ℝ}
    (hq : 1 ≤ q)
    (hc : C.Within q A) (hh : H.Within q B) (hu : U.Within q D) :
    (joined (box L o) C H U).Within q (D*(B*A)) := by
  have hadd : ∀ z v, length₁ (z + v) ≤ length₁ z + length₁ v := by
    intro z v
    unfold length₁
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun _ _ => Int.natAbs_add_le _ _
  have h := Kernel.chain_weight hq hc hh (fun _ z => z) (fun _ => hadd)
  exact Kernel.chain_weight hq h hu _ (carry_length o)

theorem push_within (o : Site) {x : Row E} {K : Kernel L E}
    (hq : 1 ≤ q) (hx : x.Within q A) (hk : K.Within q B) :
    (push (box L o) x K).Within q (B*A) := by
  have hq0 : 0 ≤ q := by linarith
  have he := push_weight o x K hq hx.1 hk.1
  have hn : 0 ≤ ∑' p, K.weight q p :=
    tsum_nonneg fun _ => mul_nonneg (pow_nonneg hq0 _) (norm_nonneg _)
  exact ⟨he.1, he.2.trans (mul_le_mul hk.2 hx.2
    (tsum_nonneg fun _ => mul_nonneg (pow_nonneg hq0 _) (norm_nonneg _)) (hn.trans hk.2))⟩

omit [NormedSpace ℝ E] in
theorem merge_within {x y : Row E} (hx : x.Within q A) (hy : y.Within q B) :
    (merge x y).Within q (A+B) := by
  refine ⟨Summable.sum _ hx.1 hy.1, ?_⟩
  exact (Summable.tsum_sum (f := (merge x y).weight q) hx.1 hy.1).trans_le (add_le_add hx.2 hy.2)

theorem uniform_offset (layers : ℕ → Layer L E) (o : ℕ → Site) (g : Row E)
    {c : ℝ} (hc : 1 ≤ c) (hq : 1 ≤ q) (hA : 0 ≤ A) (hg : g.Within q A)
    (n : ℕ) (hs : ∀ i < n, (layers i).cell = box L (o i))
    (h1 : ∀ i < n, (layers i).single.Within q c)
    (h2 : ∀ i < n, (layers i).mixed.Within q c)
    (h3 : ∀ i < n, (layers i).join.Within q (c*c^i)) :
    (evolve layers g n).1.Within q (A*c^n) ∧
    (evolve layers g n).2.Within q (A*(2*c^2)^n) := by
  have hc0 : 0 ≤ c := by linarith
  induction n with
  | zero =>
    simp only [evolve, pow_zero, mul_one]
    letI : Fintype (emptyRow E).I := inferInstanceAs (Fintype Empty)
    refine ⟨hg, (hasSum_fintype _).summable, ?_⟩
    simpa [emptyRow] using hA
  | succ n ih =>
    obtain ⟨hG,hK⟩ := ih (fun i hi => hs i (Nat.lt_succ_of_lt hi))
      (fun i hi => h1 i (Nat.lt_succ_of_lt hi)) (fun i hi => h2 i (Nat.lt_succ_of_lt hi))
      (fun i hi => h3 i (Nat.lt_succ_of_lt hi))
    have hG' := push_within (o n) hq hG (h1 n (Nat.lt_succ_self _))
    have hK' := merge_within (push_within (o n) hq hK (h2 n (Nat.lt_succ_self _)))
      (push_within (o n) hq hG (h3 n (Nat.lt_succ_self _)))
    simp only [evolve, hs n (Nat.lt_succ_self n)]
    constructor
    · rwa [show A*c^(n+1) = c*(A*c^n) by ring]
    · refine ⟨hK'.1, hK'.2.trans ?_⟩
      have hp := pow_le_pow_left₀ (sq_nonneg c) (show c^2 ≤ 2*c^2 by nlinarith) n
      calc
        _ = c*(A*(2*c^2)^n) + c*A*(c^2)^n := by rw [← pow_mul, mul_comm 2 n, pow_mul]; ring
        _ ≤ c*(A*(2*c^2)^n) + c*A*(2*c^2)^n :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_left hp (by positivity))
        _ = (2*c) * (A*(2*c^2)^n) := by ring
        _ ≤ (2*c^2) * (A*(2*c^2)^n) :=
          mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
        _ = _ := by ring

end XuGap.Sprint02

#print axioms XuGap.Sprint02.Kernel.chain_weight
#print axioms XuGap.Sprint02.joined_weight
#print axioms XuGap.Sprint02.push_within
#print axioms XuGap.Sprint02.merge_within
#print axioms XuGap.Sprint02.uniform_offset
