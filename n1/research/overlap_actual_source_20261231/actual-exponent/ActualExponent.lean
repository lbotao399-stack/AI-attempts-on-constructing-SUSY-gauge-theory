import GradedConvolution

/-! The actual finite nilpotent coefficient exponential, with literal powers
and factorials. D([])=0 makes powers above word length vanish. The anchored
law is the derivative identity of these powers; the (n+1) multiplier cancels
(n+1)! exactly, not heuristically or only for distinct labels. -/
set_option autoImplicit false
noncomputable section
namespace Step17Prep.Exponent
open Step17Prep.Subset
open scoped BigOperators
variable {L : Type}

def power (grade : L → Bool) (D : Coeff L) : ℕ → Coeff L
  | 0 => oneCoeff
  | n+1 => conv grade D (power grade D n)

@[simp] theorem power_zero (grade : L → Bool) (D : Coeff L) : power grade D 0 = oneCoeff := rfl
@[simp] theorem power_succ (grade : L → Bool) (D : Coeff L) (n : ℕ) :
    power grade D (n+1) = conv grade D (power grade D n) := rfl

/-- Every split conserves positional length (not the number of distinct
physical labels). -/
theorem split_lengths (grade : L → Bool) (w : List L) (p : Split L) (hp : p ∈ splits grade w) :
    p.removed.length + p.kept.length = w.length := by
  induction w generalizing p with
  | nil => simp [splits] at hp; subst p; rfl
  | cons a w ih =>
    simp only [splits,List.mem_append,List.mem_map] at hp
    rcases hp with ⟨q,hq,rfl⟩|⟨q,hq,rfl⟩ <;>
      have he := ih q hq <;> simp only [removeHead,keepHead,List.length_cons] <;> omega

/-- True nilpotence on a fixed finite positional word, not nilpotence on an
infinite source family all at once. -/
theorem power_vanish (grade : L → Bool) (D : Coeff L) (hD : D [] = 0)
    (n : ℕ) (w : List L) (h : w.length < n) : power grade D n w = 0 := by
  induction n generalizing w with
  | zero => omega
  | succ n ih =>
    rw [power_succ]
    unfold conv correctedValue
    have hz : (splits grade w).map (fun p => p.sign*D p.removed*power grade D n p.kept) =
        (splits grade w).map (fun _ => (0:ℂ)) := by
      apply List.map_congr_left
      intro p hp
      by_cases he : p.removed = []
      · simp [he,hD]
      · have hlen : 0 < p.removed.length := by
          cases hr : p.removed with
          | nil => exact (he hr).elim
          | cons b t => simp
        have hs := split_lengths grade w p hp
        have hk : p.kept.length < n := by omega
        rw [ih p.kept hk,mul_zero]
    rw [hz]
    simp

/-- The anchored coefficient of a power counts the distinguished first
position's block n+1 times. Algebraically this is Leibniz + even-source
commutation and signed convolution associativity. -/
theorem head_power_succ (grade : L → Bool) (D : Coeff L) (hD : EvenCoeff grade D)
    (a : L) (n : ℕ) :
    head a (power grade D (n+1)) = (n+1:ℕ) • (conv grade (head a D) (power grade D n)) := by
  induction n with
  | zero => simp [conv_one_right]
  | succ n ih =>
    rw [power_succ,head_conv_even grade a D _ hD,ih]
    -- nsmul on coefficients is the same as complex scalar multiplication.
    have hc : ∀ (k : ℕ) (F : Coeff L), k • F = (k:ℂ) • F := by
      intro k F
      funext w
      simp [Pi.smul_apply,nsmul_eq_mul,smul_eq_mul]
    rw [hc,conv_smul_right,← conv_assoc,conv_comm_even grade D (head a D) hD,conv_assoc]
    rw [← power_succ]
    funext w
    simp only [Pi.add_apply,Pi.smul_apply,nsmul_eq_mul,smul_eq_mul,Nat.cast_succ]
    ring

/-- Literal coefficient of the finite formal sum of convolution powers,
including the factorial denominators of exp(D). -/
def truncExp (grade : L → Bool) (D : Coeff L) (N : ℕ) : Coeff L :=
  ∑ n ∈ Finset.range (N+1), ((n.factorial:ℂ)⁻¹) • power grade D n

def actualExp (grade : L → Bool) (D : Coeff L) : Coeff L :=
  fun w => truncExp grade D w.length w

/-- Literal finite factorial coefficient on each fixed word. -/
theorem truncExp_apply (grade : L → Bool) (D : Coeff L) (N : ℕ) (w : List L) :
    truncExp grade D N w = ∑ n ∈ Finset.range (N+1), (n.factorial:ℂ)⁻¹ * power grade D n w := by
  simp [truncExp,Finset.sum_apply,smul_eq_mul]

theorem exp_pad (grade : L → Bool) (D : Coeff L) (hD : D [] = 0)
    (w : List L) (N : ℕ) (hN : w.length ≤ N) : truncExp grade D N w = actualExp grade D w := by
  unfold actualExp
  rw [truncExp_apply,truncExp_apply]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro n hn hnot
  have hn' : w.length < n := by
    have := Finset.mem_range.not.mp hnot
    omega
  rw [power_vanish grade D hD n w hn',mul_zero]

theorem conv_truncExp (grade : L → Bool) (D A : Coeff L) (N : ℕ) :
    conv grade A (truncExp grade D N) =
      ∑ n ∈ Finset.range (N+1), ((n.factorial:ℂ)⁻¹) • conv grade A (power grade D n) := by
  induction N with
  | zero => simp [truncExp,conv_one_right]
  | succ N ih =>
    simp only [truncExp] at ih ⊢
    rw [Finset.sum_range_succ (fun n => ((n.factorial:ℂ)⁻¹) • power grade D n) (N+1),
      conv_add_right,conv_smul_right,ih,
      Finset.sum_range_succ (fun n => ((n.factorial:ℂ)⁻¹) • conv grade A (power grade D n)) (N+1)]

/-- On w, truncate the exponent at the length of w before convolution:
every retained subword is shorter, so the choice of truncation is exact. -/
theorem conv_actualExp_at (grade : L → Bool) (D A : Coeff L) (hD : D [] = 0) (w : List L) :
    conv grade A (actualExp grade D) w = conv grade A (truncExp grade D w.length) w := by
  unfold conv correctedValue
  congr 1
  apply List.map_congr_left
  intro p hp
  rw [exp_pad grade D hD p.kept w.length (split_sublists grade w p hp).2.length_le]

/-- The factorial cancellation happens exactly in ℂ, including n=0. -/
lemma factorial_cancel (n : ℕ) (z : ℂ) :
    ((n+1).factorial:ℂ)⁻¹ * ((n+1:ℕ):ℂ) * z = (n.factorial:ℂ)⁻¹ * z := by
  rw [Nat.factorial_succ,Nat.cast_mul,mul_inv]
  have h : ((n+1:ℕ):ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  calc
    _ = (((n+1:ℕ):ℂ)⁻¹ * ((n+1:ℕ):ℂ)) * (n.factorial:ℂ)⁻¹ * z := by ring
    _ = _ := by rw [inv_mul_cancel₀ h,one_mul]

/-- The actual factorial exponential satisfies the anchored coefficient
identity consumed by ScalarExponentFactor. No anchor-law hypothesis is left. -/
theorem actualExp_anchor (grade : L → Bool) (D : Coeff L)
    (hzero : D [] = 0) (heven : EvenCoeff grade D) : AnchoredExpLaw grade D (actualExp grade D) := by
  constructor
  · simp [actualExp,truncExp_apply,oneCoeff]
  · intro a w
    change actualExp grade D (a::w) = conv grade (head a D) (actualExp grade D) w
    change truncExp grade D (a::w).length (a::w) = conv grade (head a D) (actualExp grade D) w
    rw [List.length_cons,truncExp_apply,Finset.sum_range_succ']
    simp only [power_zero,oneCoeff,List.cons_ne_nil,if_false,mul_zero,add_zero]
    rw [conv_actualExp_at grade D _ hzero,conv_truncExp,Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro n hn
    have he := congrFun (head_power_succ grade D heven a n) w
    change power grade D (n+1) (a::w) = (n+1:ℕ) • _ at he
    rw [he,nsmul_eq_mul]
    simp only [Pi.smul_apply,smul_eq_mul]
    rw [← mul_assoc,factorial_cancel]

#print axioms split_lengths
#print axioms power_vanish
#print axioms head_power_succ
#print axioms truncExp_apply
#print axioms exp_pad
#print axioms conv_truncExp
#print axioms conv_actualExp_at
#print axioms factorial_cancel
#print axioms actualExp_anchor
end Step17Prep.Exponent
