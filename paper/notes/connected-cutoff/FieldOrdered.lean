import FieldTensor
import Mathlib.Analysis.Calculus.ContDiff.WithLp

/-! # The paired tensor has the ordered support required in Paper.Target -/
namespace Paper.Reflection
open scoped SchwartzMap ContDiff Topology
noncomputable section
variable {k r : ℕ} (a : ℝ) (f : 𝓢(Fin k → Space,ℂ)) (g : 𝓢(Fin r → Space,ℂ))

theorem mirrorPosition_twice (x : Space) :
    mirrorPosition a (mirrorPosition a x) = x := by
  ext i
  by_cases hi : i = 3 <;> simp [mirrorPosition,hi]

theorem mirrorPosition_smooth : ContDiff ℝ ∞ (mirrorPosition a) := by
  apply (contDiff_piLp 2).mpr
  intro i
  change ContDiff ℝ ∞ (fun x : Space => if i = 3 then -a - x 3 else x i)
  split_ifs <;> fun_prop

theorem pairedTest_smooth : ContDiff ℝ ∞ (pairedTest a f g) := by
  let L : (Fin (r+k) → Space) → Fin k → Space := fun y j =>
    mirrorPosition a (y (Fin.natAdd r (Fin.rev j)))
  let R : (Fin (r+k) → Space) → Fin r → Space := fun y i => y (Fin.castAdd k i)
  have hl : ContDiff ℝ ∞ L :=
    contDiff_pi.mpr fun j => (mirrorPosition_smooth a).comp (contDiff_apply ℝ Space _)
  have hr : ContDiff ℝ ∞ R := contDiff_pi.mpr fun i => contDiff_apply ℝ Space _
  exact (Complex.conjCLE.contDiff.comp (f.smooth'.comp hl)).mul (g.smooth'.comp hr)

def joinedPositions (p : (Fin k → Space) × (Fin r → Space)) : Fin (r+k) → Space :=
  Fin.append p.2 (fun j => mirrorPosition a (p.1 (Fin.rev j)))

theorem joinedPositions_continuous :
    Continuous (joinedPositions (k:=k) (r:=r) a) := by
  apply continuous_pi
  intro i
  induction i using Fin.addCases with
  | left i => simp only [joinedPositions,Fin.append_left]; fun_prop
  | right j =>
    simp only [joinedPositions,Fin.append_right]
    exact (mirrorPosition_smooth a).continuous.comp ((continuous_apply _).comp continuous_fst)

theorem pairedTest_support :
    Function.support (pairedTest a f g) ⊆
      joinedPositions a '' (tsupport f ×ˢ tsupport g) := by
  intro y hy
  let p := (fun j : Fin k => mirrorPosition a (y (Fin.natAdd r (Fin.rev j))),
    fun i : Fin r => y (Fin.castAdd k i))
  change star (f p.1) * g p.2 ≠ 0 at hy
  refine ⟨p,⟨subset_tsupport _ ?_,subset_tsupport _ (right_ne_zero_of_mul hy)⟩,?_⟩
  · change f p.1 ≠ 0
    intro hz
    exact hy (by rw [hz,star_zero,zero_mul])
  · simp only [joinedPositions,p,Fin.rev_rev,mirrorPosition_twice,Fin.append_castAdd_natAdd]

variable {f g} (hf : TimeOrdered f) (hg : TimeOrdered g)

include hf hg in
theorem pairedTest_tsupport :
    tsupport (pairedTest a f g) ⊆ joinedPositions a '' (tsupport f ×ˢ tsupport g) :=
  closure_minimal (pairedTest_support a f g)
    (((hf.1.prod hg.1).image (joinedPositions_continuous a)).isClosed)

include hf hg in
theorem pairedTest_compact : HasCompactSupport (pairedTest a f g) :=
  ((hf.1.prod hg.1).image (joinedPositions_continuous a)).of_isClosed_subset
    (isClosed_tsupport _) (pairedTest_tsupport a hf hg)

def orderedPairTest (hf : TimeOrdered f) (hg : TimeOrdered g) :
    𝓢(Fin (r+k) → Space,ℂ) :=
  (pairedTest_compact a hf hg).toSchwartzMap (pairedTest_smooth a f g)

theorem orderedPairTest_apply (y : Fin (r+k) → Space) :
    orderedPairTest a hf hg y = pairedTest a f g y := rfl

theorem orderedPairTest_timeOrdered (ha : 0 ≤ a)
    (hp : ∀ y ∈ tsupport f, ∀ j, 0 < y j 3)
    (hq : ∀ y ∈ tsupport g, ∀ j, 0 < y j 3) :
    TimeOrdered (orderedPairTest a hf hg) := by
  refine ⟨pairedTest_compact a hf hg,?_⟩
  intro y hy
  obtain ⟨⟨u,v⟩,⟨hu,hv⟩,rfl⟩ := pairedTest_tsupport a hf hg hy
  intro i j hij
  induction i using Fin.addCases with
  | left i =>
    induction j using Fin.addCases with
    | left j =>
      simp only [joinedPositions,Fin.append_left]
      exact hg.2 hv i j hij
    | right j =>
      simp only [joinedPositions,Fin.append_left,Fin.append_right]
      change -a - u (Fin.rev j) 3 < v i 3
      linarith [hp u hu (Fin.rev j),hq v hv i]
  | right i =>
    induction j using Fin.addCases with
    | left j =>
      have h : r + i.val < j.val := hij
      omega
    | right j =>
      simp only [joinedPositions,Fin.append_right]
      change -a - u (Fin.rev j) 3 < -a - u (Fin.rev i) 3
      have h : i < j := by simpa using hij
      exact sub_lt_sub_left (hf.2 hu _ _ (Fin.rev_lt_rev.mpr h)) _

theorem pairedTest_pointwise (y : Fin (r+k) → Space) :
    Filter.Tendsto (fun t => pairedTest t f g y) (𝓝 a) (𝓝 (pairedTest a f g y)) := by
  apply Continuous.tendsto
  change Continuous (fun t : ℝ =>
    star (f (fun j => mirrorPosition t (y (Fin.natAdd r (Fin.rev j))))) *
      g (fun i => y (Fin.castAdd k i)))
  refine ((f.continuous.comp ?_).star).mul continuous_const
  apply continuous_pi
  intro j
  apply ContDiff.continuous (𝕜:=ℝ) (n:=∞)
  apply (contDiff_piLp 2).mpr
  intro i
  simp only [mirrorPosition]
  split_ifs <;> fun_prop

open Filter

include hf in
theorem positiveWindow_eventually (hp : ∀ y ∈ tsupport f, ∀ j, 0 < y j 3)
    (N : ℕ → ℕ+) (a : ℕ → ℝ) (ha : ∀ n, 0 < a n) (hz : Tendsto a atTop (𝓝 0))
    (hn : Tendsto (fun n => ((N n).val : ℝ) * a n) atTop atTop) :
    ∀ᶠ n in atTop, positiveWindow (N n) (a n) f := by
  have hc : Continuous (fun y : Fin k → Space => fun j => y j 3) := by fun_prop
  obtain ⟨C,hC⟩ := hf.1.exists_bound_of_continuousOn hc.continuousOn
  filter_upwards [hz.eventually (gt_mem_nhds zero_lt_one),
    hn.eventually (eventually_gt_atTop (2*C+3))] with n hu hv
  intro y hy j
  have hys : y ∈ tsupport f := subset_tsupport _ hy
  have ht : y j 3 ≤ C :=
    (le_abs_self _).trans ((norm_le_pi_norm (fun i => y i 3) j).trans (hC y hys))
  have he : ((N n).val : ℝ) ≤ 2 * (↑((N n).val/2) : ℝ) + 1 := by
    exact_mod_cast (show (N n).val ≤ 2*((N n).val/2) + 1 by omega)
  exact ⟨(hp y hys j).le,by linarith [mul_le_mul_of_nonneg_right he (ha n).le]⟩

theorem orderedPairTest_tendsto (a : ℕ → ℝ) (hz : Tendsto a atTop (𝓝 0))
    (y : Fin (r+k) → Space) :
    Tendsto (fun n => orderedPairTest (a n) hf hg y) atTop (𝓝 (orderedPairTest 0 hf hg y)) :=
  (pairedTest_pointwise (f:=f) (g:=g) 0 y).comp hz

end
end Paper.Reflection
