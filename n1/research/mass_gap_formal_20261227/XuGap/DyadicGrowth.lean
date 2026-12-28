import XuGap.PhysicalLift
import XuGap.Resolution

/-!
# A common polynomial order and an exhaustion with a movable first endpoint

The constants cover simultaneous choices of tensor component, starting
energy and number of intervals. The first endpoint may move inside the
initial band without changing the majorant on any subsequent endpoint.
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (S : JointSpectrum H)


theorem fifth_dyadic {D : ℝ → H →L[ℂ] H} {B : ℝ} {m : ℕ}
    (w : FieldGrowth D 5 B m) {e : ℝ} (he : 0 < e) (hu : e ≤ 1) (j : ℕ) :
    ‖D (2^(j+1)*e)‖ ≤ B * 3^(5+m) * e^5 * (2^j)^(5+m) := by
  have h := w.fifth_band (⟨e,he,hu⟩ : GapScale) (by positivity : 0 < (2:ℝ)^(j+1))
  rw [fifth_norm] at h
  change ‖D (2^(j+1)*e)‖ / e^5 ≤ _ at h
  have h1 : (1:ℝ) + 2^(j+1) ≤ 3 * 2^j := by
    rw [pow_succ]
    linarith [one_le_pow₀ (n := j) (by norm_num : (1:ℝ) ≤ 2)]
  refine ((div_le_iff₀ (by positivity : 0 < e^5)).mp h).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (by positivity) h1 (5+m)) w.constant)
    (by positivity : 0 ≤ e^5)).trans_eq ?_
  rw [mul_pow]
  ring

variable {κ : Type*} [Fintype κ] [Nonempty κ]

def DyadicGrowth (D : κ → ℝ → H →L[ℂ] H) (K : ℝ) (m : ℕ) : Prop :=
  0 ≤ K ∧ ∀ e : ℝ, 0 < e → e ≤ 1 → ∀ j : ℕ, ∀ p,
    ‖D p (2^(j+1)*e)‖ ≤ K * e^5 * (2^j)^m

variable [CompleteSpace H]

theorem sector_growth {J : JointSpectrum H} (A : κ → PointForm J.resolution.pieces)
    (h : ∀ p, ∃ e₀ C : ℝ, 0 < e₀ ∧ ∀ e, 0 < e → e ≤ e₀ →
      ‖originOp (A p) e‖ ≤ C * e^5) :
    ∃ K m, DyadicGrowth (fun p => originOp (A p)) K m := by
  have hex (p : κ) : ∃ B m, FieldGrowth (originOp (A p)) 5 B m := by
    obtain ⟨_,_,he,hb⟩ := h p
    exact origin_growth (A p) he hb
  choose B m hm using hex
  let b (p) := B p * 3^(5+m p)
  let K := Finset.univ.sup' Finset.univ_nonempty b
  let M := Finset.univ.sup' Finset.univ_nonempty (fun p => 5 + m p)
  have hb (p) : b p ≤ K := Finset.le_sup' b (Finset.mem_univ p)
  have hM (p) : 5 + m p ≤ M := Finset.le_sup' (fun q => 5 + m q) (Finset.mem_univ p)
  have hp (p) : 0 ≤ b p := mul_nonneg (hm p).constant (by positivity)
  have hk := (hp (Classical.choice (inferInstance : Nonempty κ))).trans (hb _)
  refine ⟨K,M,hk,?_⟩
  intro e he hu j p
  refine (fifth_dyadic (hm p) he hu j).trans ?_
  exact mul_le_mul (mul_le_mul_of_nonneg_right (hb p) (by positivity))
    (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) (hM p)) (by positivity) (by positivity)

def slabEdge (e b : ℝ) (j : ℕ) : ℝ := if j = 0 then b else 2^j * e

theorem slabEdge_succ (e b : ℝ) (j : ℕ) : slabEdge e b (j+1) = 2^(j+1)*e := by
  simp [slabEdge]

theorem slabEdge_range {e b d : ℝ} (hd : 0 ≤ d) (hdb : d < b) (hbe : b ≤ e) (j : ℕ) :
    d ≤ slabEdge e b j ∧ slabEdge e b j ≤ 2^(j+1)*e ∧
      (b-d) * 2^j ≤ slabEdge e b j - d := by
  have he := hd.trans (hdb.le.trans hbe)
  have h1 : (1:ℝ) ≤ 2^j := one_le_pow₀ (by norm_num)
  have h2 := le_mul_of_one_le_left he h1
  have h3 := le_mul_of_one_le_right hd h1
  have h4 := mul_le_mul_of_nonneg_right hbe (by positivity : 0 ≤ (2:ℝ)^j)
  unfold slabEdge
  rw [pow_succ]
  split
  · subst j
    rw [pow_zero]
    constructor
    · exact hdb.le
    constructor <;> linarith
  · constructor
    · exact hdb.le.trans (hbe.trans h2)
    constructor <;> linarith

theorem slabEdge_tendsto {e : ℝ} (he : 0 < e) (b : ℝ) :
    Tendsto (slabEdge e b) atTop atTop := by
  refine ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).atTop_mul_const
    he).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with j hj
  exact (if_neg hj.ne').symm

omit [CompleteSpace H] in
theorem JointSpectrum.strong_cuts {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) (x : H) :
    Tendsto (fun n => S.cut (a n) x) atTop (𝓝 x) := by
  have hf : BoundedSymbol (fun _ => 1) :=
    ⟨measurable_const,1,fun _ => (norm_one : ‖(1 : ℂ)‖ = 1).le⟩
  have hb (n : ℕ) (p : FourMomentum) : ‖energySymbol (a n) p - 1‖ ≤ 1 := by
    unfold energySymbol
    split <;> simp
  have ht (p : FourMomentum) :
      Tendsto (fun n => energySymbol (a n) p) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [ha.eventually (eventually_ge_atTop p.1)] with n hn
    exact (if_pos hn).symm
  have ht' := S.strong (fun n => energySymbol (a n)) _ (fun _ => energySymbol_bounded _)
    hf hb ht x
  rw [S.one] at ht'
  exact ht'

#print axioms XuGap.fifth_dyadic
#print axioms XuGap.sector_growth
#print axioms XuGap.slabEdge_succ
#print axioms XuGap.slabEdge_range
#print axioms XuGap.slabEdge_tendsto
#print axioms XuGap.JointSpectrum.strong_cuts

end XuGap
