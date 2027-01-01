import OrderedLinks.Flow

/-! Use one real parameter per generator. The reversed list implements the outermost derivative at the rightmost exponential, without permuting factors. -/
namespace XuGap.OrderedLinks
noncomputable section
open scoped BigOperators

open ActualFiniteSU2OverlapU01
open Filter Topology
open scoped ContDiff

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {m n : ℕ} {t : ℝ} {V : Config m}
    {h : Fin n → Link m → Fin 3 → ℝ}

def slots (h : Fin n → Link m → Fin 3 → ℝ) :
    List (Link m → (Fin n → ℝ) →L[ℝ] (Fin 3 → ℝ)) :=
  (List.ofFn fun i : Fin n => fun e : Link m =>
    (ContinuousLinearMap.proj i : (Fin n → ℝ) →L[ℝ] ℝ).smulRight (h i e)).reverse

theorem length : (slots h).length = n := by simp [slots]

theorem slots_le [NeZero m] {W : ℝ} {P : ℕ} {o : ActualNativeFaceSelectorBall851.Site m}
    (d : ∀ i e, ‖h i e‖ ≤ W*LocalRows.tau P o e.1) :
    ∀ A ∈ slots h, ∀ e, ‖A e‖ ≤ W*LocalRows.tau P o e.1 := by
  intro A hA e
  rw [slots,List.mem_reverse,List.mem_ofFn] at hA
  obtain ⟨i,rfl⟩ := hA
  refine ContinuousLinearMap.opNorm_le_bound _ ((norm_nonneg _).trans (d i e)) fun y => ?_
  change ‖y i • h i e‖ ≤ _
  rw [norm_smul,mul_comm]
  exact mul_le_mul (d i e) ((pi_norm_le_iff_of_nonneg (norm_nonneg y)).mp le_rfl i)
    (norm_nonneg _) ((norm_nonneg _).trans (d i e))

theorem factors (y : Fin n → ℝ) (e : Link m) :
    word (slots h) t y e =
      (List.ofFn fun i => HeldChart.link (t • (y i • h i e))).reverse.prod := by
  rw [word,slots,List.map_reverse,List.map_ofFn]
  rfl

theorem flow_eq (t : ℝ) (h : Fin n → Link m → Fin 3 → ℝ) (y : Fin n → ℝ) (V : Config m) :
    flow t h y V = ordered (slots h) V t y := by
  induction n generalizing V with
  | zero =>
    funext e
    simp only [flow,ordered,factors,List.ofFn_zero,List.reverse_nil,List.prod_nil,one_mul]
  | succ n ih =>
    rw [flow,ih]
    funext e
    rw [ordered,ordered,factors,factors,List.ofFn_succ (n := n),
      List.reverse_cons,List.prod_append,List.prod_singleton,mul_assoc]
    rfl

theorem expansion (y : Fin n → ℝ) :
    ∑ i, y i • (Pi.single i 1 : Fin n → ℝ) = y := by
  funext j
  rw [Finset.sum_apply,Finset.sum_eq_single j]
  · simp
  · intro i _ h
    simp [Pi.single_eq_of_ne h.symm]
  simp

end
end XuGap.OrderedLinks
#print axioms XuGap.OrderedLinks.slots
#print axioms XuGap.OrderedLinks.length
#print axioms XuGap.OrderedLinks.slots_le
#print axioms XuGap.OrderedLinks.factors
#print axioms XuGap.OrderedLinks.flow_eq
#print axioms XuGap.OrderedLinks.expansion
