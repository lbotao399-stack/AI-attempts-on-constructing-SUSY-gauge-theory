import XuGap.Sprint19WeightedWindow

/-!
# Exact compression agreement and the physical scale of the entire budget

Exact agreement can be checked after the Gram sums, even between different
row presentations. The estimates for unequal compressions are stated here
with the source and its change measured in units of 1 / sqrt(y).
-/

noncomputable section
namespace XuGap.Sprint19
open MeasureTheory Real
variable {I T G R R' J Q Ω E : Type*} [Fintype I] [DecidableEq I]
  [Fintype T] [DecidableEq T] [DecidableEq G] [Fintype R] [Fintype R']
  [Fintype J] [MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
  {w : Windows I G} {a k u K y : ℝ} {ε δ S : I → ℝ}

omit [Fintype I] [DecidableEq I] in
/-- In particular the two affine row spaces need not have the same size.
All physical query and support data are still needed for a signed reading. -/
theorem Windows.params_of_compressions {A : Rows G R} {P : Rows G R'}
    (hg : ∀ i, w.gram A i = w.gram P i) (hj : ∀ i, w.source A i = w.source P i) :
    w.cov A = w.cov P ∧ w.mean A = w.mean P := by
  have cols (i : I) : w.col A i = w.col P i := by
    unfold Windows.col
    rw [hg i]
  constructor
  · ext i j
    simp only [Windows.cov, Matrix.of_apply, Windows.entry, cols]
  · funext i
    simp only [Windows.mean, cols, hj]

theorem Slice.same_fiber {X Y : Chart I} (h : X = Y) (hX : Band X.C k u) (hY : Band Y.C k u)
    (e : T ↪ I) (s : I → ℝ) :
    Slice.fiber e (A := X) hX s = Slice.fiber e (A := Y) hY s := by
  subst Y
  rfl

theorem Roster.exact_held {A : Rows G R} {P : Rows G R'}
    (hg : ∀ i, w.gram A i = w.gram P i) (hj : ∀ i, w.source A i = w.source P i)
    (hA : Band (w.cov A) k u) (hP : Band (w.cov P) k u)
    (e : T ↪ I) (s : I → ℝ) (H : History T Ω) (L : Roster J Q)
    (b c : Ω → Q → Bool) (f g : J → Ω → E) (owner : J → E)
    (hd : ∀ᵐ z ∂H.base, z ∉ L.disagreement b c)
    (hv : ∀ᵐ z ∂H.base, ∀ j, L.accepts b j z → f j z = g j z) :
    H.read (Slice.fiber e (A := hA.chart (w.mean A)) hA s) a (L.total b f owner) =
      H.read (Slice.fiber e (A := hP.chart (w.mean P)) hP s) a (L.total c g owner) := by
  obtain ⟨hc, hm⟩ := Windows.params_of_compressions hg hj
  rw [Slice.same_fiber (chart_eq_of_params hA hP hc hm) hA hP e s]
  apply integral_congr_ae
  filter_upwards [hd, hv] with z hz he
  rw [L.total_eq b c f owner g hz he]

omit [DecidableEq I] in
theorem budget_scaled (ha : 0 < a) (y : ℝ) (k K : ℝ) (ε δ S : I → ℝ) :
    budget a k K ε (fun i => δ i / √y) (fun i => S i / √y) =
      budget (a / y) k K ε δ S := by
  unfold budget
  congr 2
  apply Finset.sum_congr rfl
  intro i _
  rw [Real.sqrt_div ha.le, show S i / √y * (K ^ 2 * ε i) + δ i / √y * K =
    (S i * (K ^ 2 * ε i) + δ i * K) / √y by ring]
  ring

omit [DecidableEq I] in
theorem budget_guarded (ha : 0 < a) (hy : 0 < y) (hu : a ≤ 2 * y)
    (hk : 0 < k) (K : ℝ) (ε δ S : I → ℝ) :
    budget a k K ε (fun i => δ i / √y) (fun i => S i / √y) ≤
      budget 2 k K ε δ S := by
  rw [budget_scaled ha y]
  unfold budget
  refine add_le_add_left (mul_le_mul_of_nonneg_left (Finset.sum_le_sum ?_) hk.le) _
  intro i _
  rw [mul_pow, mul_pow (√2), Real.sq_sqrt (div_pos ha hy).le, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hy).mpr hu) (sq_nonneg _)

/-- In physical variables both the signed moments and the disagreement
probabilities are still evaluated at a. Only the numerical bound changes. -/
theorem Roster.guarded_read [Fintype G] {A P : Rows G R}
    (hw : w.Control A P K ε (fun i => δ i / √y) (fun i => S i / √y))
    (hA : Band (w.cov A) k u) (hP : Band (w.cov P) k u)
    (ha : 0 < a) (hy : 0 < y) (hu : a ≤ 2 * y) (H : History I Ω)
    (L : Roster J Q) (b c : Ω → Q → Bool) (f g : J → Ω → E) (owner : J → E)
    (mb : ∀ q, Measurable fun z => b z q) (mc : ∀ q, Measurable fun z => c z q) :
    let X := hA.chart (w.mean A)
    let Y := hP.chart (w.mean P)
    let F := L.total b f owner
    let W := L.total c g owner
    let D := L.disagreement b c
    H.FiniteRead X a F → H.FiniteRead Y a W →
    ‖H.read X a F - H.read Y a W‖ ≤
      √((budget 2 k K ε δ S / 2 + (H.massOn X a D + H.massOn Y a D)) *
        (H.second X a F + H.second Y a W)) + H.retained X Y a D F W := by
  intro X Y F W D hf hg
  exact History.compare_hard ha hf hg (L.measurable_disagreement b c mb mc)
    ((hw.entropy_price ha hA hP).trans (budget_guarded ha hy hu hA.kpos K ε δ S))

end XuGap.Sprint19

#print axioms XuGap.Sprint19.Windows.params_of_compressions
#print axioms XuGap.Sprint19.Slice.same_fiber
#print axioms XuGap.Sprint19.Roster.exact_held
#print axioms XuGap.Sprint19.budget_scaled
#print axioms XuGap.Sprint19.budget_guarded
#print axioms XuGap.Sprint19.Roster.guarded_read
