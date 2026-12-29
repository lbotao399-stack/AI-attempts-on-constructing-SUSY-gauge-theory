import XuGap.Sprint02MaskedWindow
import XuGap.Sprint02Sublattice

/-!
A fixed exponential rate for the displacement of a carried slot.
The estimate concerns that displacement only. Other query, curvature
and flag supports need their own length and mask estimates.
-/

noncomputable section
namespace XuGap.Sprint02

def length₁ (r : Site) : ℕ := ∑ k, (r k).natAbs

variable {L : ℕ} [NeZero L]

theorem carry_axis (o : Site) (u : Digit L) (r : Site) (k : Fin 4) :
    (carry (box L o) u r k).natAbs ≤ (r k).natAbs := by
  let a := (u - residue L o) k
  let b := (u + residue L r - residue L o) k
  let c := carry (box L o) u r k
  have he : o k + (a.val : ℤ) + r k = o k + (b.val : ℤ) + c * (L : ℤ) :=
    regroup_site (box L o) u r k
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  have hL : 0 ≤ (L : ℤ) - 1 := by omega
  change c.natAbs ≤ _
  rcases lt_trichotomy c 0 with hn | hz | hp
  · have hm := mul_nonneg (show 0 ≤ -c - 1 by omega) hL
    have hc : r k ≤ c := by linarith
    omega
  · simp [hz]
  · have hm := mul_nonneg (show 0 ≤ c - 1 by omega) hL
    have hc : c ≤ r k := by linarith
    omega

theorem carry_length (o : Site) (u : Digit L) (r v : Site) :
    length₁ (carry (box L o) u r + v) ≤ length₁ r + length₁ v := by
  unfold length₁
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ =>
    (Int.natAbs_add_le _ _).trans (Nat.add_le_add_right (carry_axis o u r k) _)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def Row.weight (x : Row E) (q : ℝ) (i : x.I) := q ^ length₁ (x.pos i) * ‖x.d i‖
def Kernel.weight (K : Kernel L E) (q : ℝ) (p : Digit L × K.V) :=
  q ^ length₁ (K.off p) * ‖K.op p‖

theorem push_weight (o : Site) (x : Row E) (K : Kernel L E) {q : ℝ} (hq : 1 ≤ q)
    (hx : Summable (x.weight q)) (hk : Summable (K.weight q)) :
    Summable ((push (box L o) x K).weight q) ∧
      (∑' i, (push (box L o) x K).weight q i) ≤
        (∑' p, K.weight q p) * (∑' i, x.weight q i) := by
  have hq0 : 0 ≤ q := by linarith
  let f := fun p : (Digit L × K.V) × x.I => K.weight q p.1 * x.weight q p.2
  have hf : Summable f := hk.mul_of_nonneg hx
    (fun _ => mul_nonneg (pow_nonneg hq0 _) (norm_nonneg _))
    (fun _ => mul_nonneg (pow_nonneg hq0 _) (norm_nonneg _))
  have hb : ∀ p, (push (box L o) x K).weight q p ≤ f (landing x K p) := by
    intro p
    let a := (landing x K p).1
    let i := p.2
    change q ^ length₁ (carry (box L o) p.1.1 (x.pos i) + K.off a) * ‖K.op a (x.d i)‖ ≤
      (q ^ length₁ (K.off a) * ‖K.op a‖) * (q ^ length₁ (x.pos i) * ‖x.d i‖)
    calc
      _ ≤ q ^ (length₁ (x.pos i) + length₁ (K.off a)) * (‖K.op a‖ * ‖x.d i‖) :=
        mul_le_mul (pow_le_pow_right₀ hq (carry_length _ _ _ _)) ((K.op a).le_opNorm _)
          (norm_nonneg _) (pow_nonneg hq0 _)
      _ = _ := by rw [pow_add]; ring
  have hperm : Summable (f ∘ landing x K) := (landing x K).summable_iff.mpr hf
  have hs : Summable ((push (box L o) x K).weight q) :=
    Summable.of_nonneg_of_le (fun _ => mul_nonneg (pow_nonneg hq0 _) (norm_nonneg _)) hb hperm
  exact ⟨hs, (hs.tsum_le_tsum hb hperm).trans_eq
    (((landing x K).tsum_eq f).trans (hk.tsum_mul_tsum hx hf).symm)⟩

omit [NormedSpace ℝ E] in
theorem missing_weight (x : Row E) (s : Set x.I) {q : ℝ} (hq : 1 ≤ q)
    (hx : Summable (x.weight q)) (R : ℕ) (hR : ∀ i ∉ s, R ≤ length₁ (x.pos i)) :
    q^R * x.missing s ≤ ∑' i, x.weight q i := by
  have hq0 : 0 ≤ q := by linarith
  unfold Row.missing
  rw [← tsum_mul_left]
  exact Summable.tsum_le_tsum_of_inj (fun i : ↑sᶜ => i.val) Subtype.val_injective
    (fun _ _ => mul_nonneg (pow_nonneg hq0 _) (norm_nonneg _))
    (fun i => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq (hR i i.property)) (norm_nonneg _))
    ((x.absSum.subtype sᶜ).mul_left _) hx

end XuGap.Sprint02

#print axioms XuGap.Sprint02.carry_axis
#print axioms XuGap.Sprint02.carry_length
#print axioms XuGap.Sprint02.push_weight
#print axioms XuGap.Sprint02.missing_weight
