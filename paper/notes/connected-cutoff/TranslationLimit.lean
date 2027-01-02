import ShiftReadings
import OrderedMotion

/-! # Continuous translation invariance of the mixed lattice readings

For each ordered test, the lattice and its translate differ by a quantity
tending to zero.  The only assumption on the readings is pointwise
boundedness on fixed ordered tests.  In particular, every pointwise limit
on those tests is invariant under all simultaneous Euclidean translations.
-/
namespace Paper.Reflection
open Filter
open scoped SchwartzMap Topology
noncomputable section
variable {k : ℕ} {F : 𝓢(Fin k → Space,ℂ)}
    (N : ℕ → ℕ+) (a β : ℕ → ℝ) (w : SU2 → ℝ)
    (Z : ℕ → Matrix Field Field ℂ) (l : Fin k → Field)
    (ha : ∀ n, 0 < a n) (hz : Tendsto a atTop (𝓝 0))
    (hn : Tendsto (fun n => ((N n).val : ℝ) * a n) atTop atTop)
    (h : ∀ φ : 𝓢(Fin k → Space,ℂ), TimeOrdered φ →
      ∃ C : ℝ, ∀ n, ‖latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l φ‖ ≤ C)

include ha hz hn h in
theorem latticeCorrelation_axis_nonneg (hF : TimeOrdered F) (i : Fin 4) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n =>
      latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l
        (fun y => F (y + (fun _ => t • EuclideanSpace.single i 1))) -
      latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l F) atTop (𝓝 0) := by
  let m (n : ℕ) := ⌊t / a n⌋₊
  let r (n : ℕ) := t - (m n : ℝ) * a n
  have hm (n : ℕ) : (m n : ℝ) * a n ≤ t :=
    (le_div_iff₀ (ha n)).mp (Nat.floor_le (div_nonneg ht (ha n).le))
  have hr (n : ℕ) : r n ∈ Set.Icc 0 t :=
    ⟨sub_nonneg.mpr (hm n),sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (ha n).le)⟩
  have hrz : Tendsto r atTop (𝓝 0) := by
    refine squeeze_zero (fun n => (hr n).1) (fun n => ?_) hz
    have he : t < ((m n:ℝ) + 1)*a n :=
      (div_lt_iff₀ (ha n)).mp (Nat.lt_floor_add_one _)
    unfold r
    linarith
  have he := orderedMotion_limit N a β w Z l h hF (EuclideanSpace.single i 1) ht r hr hrz
  have hc : Continuous (fun y : Fin k → Space => fun j => y j i) := by fun_prop
  obtain ⟨C,hC⟩ := hF.1.exists_bound_of_continuousOn hc.continuousOn
  have hb : ∀ y, F y ≠ 0 → ∀ j, |y j i| ≤ C :=
    fun y hy j => (norm_le_pi_norm (fun m => y m i) j).trans (hC y (subset_tsupport F hy))
  refine he.congr' ?_
  filter_upwards [hz.eventually (gt_mem_nhds zero_lt_one),
    hn.eventually (eventually_gt_atTop (2*(C+t+1)))] with n hu hv
  have hR : C + t + a n < ((N n).val:ℝ) * a n / 2 := by linarith
  exact congrArg (· - latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l F)
    (latticeCorrelation_steps (a n) (β n) w (Z n) l i F (ha n) hR hb (m n) (hm n)).symm

include ha hz hn h in
theorem latticeCorrelation_axis (hF : TimeOrdered F) (i : Fin 4) (t : ℝ) :
    Tendsto (fun n =>
      latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l
        (fun y => F (y + (fun _ => t • EuclideanSpace.single i 1))) -
      latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l F) atTop (𝓝 0) := by
  rcases le_total 0 t with ht | ht
  · exact latticeCorrelation_axis_nonneg N a β w Z l ha hz hn h hF i ht
  obtain ⟨G,hG,hg⟩ := orderedMotion_translate hF (t • EuclideanSpace.single i 1)
  have he := (latticeCorrelation_axis_nonneg N a β w Z l ha hz hn h hG i
    (neg_nonneg.mpr ht)).neg
  have hd : (fun y => G (y + (fun _ => -t • EuclideanSpace.single i 1))) = ⇑F := by
    funext y
    rw [hg]
    dsimp only
    congr 1
    ext j
    simp [neg_smul,add_assoc]
  rw [hd] at he
  simp only [hg,neg_sub,neg_zero] at he
  exact he

include ha hz hn h in
theorem latticeCorrelation_translation (hF : TimeOrdered F) (v : Space) :
    Tendsto (fun n =>
      latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l (fun y => F (y + (fun _ => v))) -
      latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l F) atTop (𝓝 0) := by
  let D (s : Finset (Fin 4)) : Space := ∑ i ∈ s, v i • EuclideanSpace.single i 1
  have hd : D Finset.univ = v := by
    simpa only [D,EuclideanSpace.basisFun_apply,EuclideanSpace.basisFun_repr] using (EuclideanSpace.basisFun (Fin 4) ℝ).sum_repr v
  suffices ∀ s, Tendsto (fun n =>
      latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l (fun y => F (y + (fun _ => D s))) -
      latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l F) atTop (𝓝 0) by
    rw [← hd]
    exact this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    have hv : (fun _ : Fin k => D ∅) = 0 := by funext j; simp [D]
    simp only [hv,add_zero,sub_self]
    exact tendsto_const_nhds
  | insert i s hi ih =>
    obtain ⟨G,hG,hg⟩ := orderedMotion_translate hF (D s)
    have he := (latticeCorrelation_axis N a β w Z l ha hz hn h hG i (v i)).add ih
    have hd' : (fun y => G (y + (fun _ => v i • EuclideanSpace.single i 1))) =
        (fun y => F (y + (fun _ => D (insert i s)))) := by
      funext y
      rw [hg]
      dsimp only
      rw [add_assoc]
      congr 2
      funext j
      simp [D,hi]
    rw [hd'] at he
    simp only [hg,sub_add_sub_cancel,zero_add] at he
    exact he

include ha hz hn in
theorem latticeLimit_translation (L : 𝓢(Fin k → Space,ℂ) → ℂ)
    (hL : ∀ φ : 𝓢(Fin k → Space,ℂ), TimeOrdered φ →
      Tendsto (fun n => latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l φ) atTop (𝓝 (L φ)))
    (hF : TimeOrdered F) (v : Space) :
    ∃ G : 𝓢(Fin k → Space,ℂ), TimeOrdered G ∧
      (⇑G = fun y => F (y + (fun _ => v))) ∧ L G = L F := by
  have hb (φ : 𝓢(Fin k → Space,ℂ)) (hφ : TimeOrdered φ) :
      ∃ C : ℝ, ∀ n, ‖latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l φ‖ ≤ C := by
    obtain ⟨C,hC⟩ := (hL φ hφ).norm.bddAbove_range
    exact ⟨C,fun n => hC (Set.mem_range_self n)⟩
  obtain ⟨G,hG,hg⟩ := orderedMotion_translate hF v
  refine ⟨G,hG,hg,?_⟩
  have he := latticeCorrelation_translation N a β w Z l ha hz hn hb hF v
  rw [← hg] at he
  exact sub_eq_zero.mp (tendsto_nhds_unique ((hL G hG).sub (hL F hF)) he)

open MeasureTheory in
include ha hz hn in
/-- The averaged reading appearing in the target is translation invariant.
No translation action on the individual sectors is assumed. -/
theorem schwinger_translation {S : Type} [MeasurableSpace S] (P : Measure S)
    (T : S → QuantumTheory)
    (hL : ∀ φ : 𝓢(Fin k → Space,ℂ), TimeOrdered φ →
      Integrable (fun s => (T s).schwinger l φ) P ∧
      Tendsto (fun n => latticeCorrelation (N:=N n) (a n) (β n) w (Z n) l φ)
        atTop (𝓝 (∫ s, (T s).schwinger l φ ∂P)))
    (hF : TimeOrdered F) (v : Space) :
    ∃ G : 𝓢(Fin k → Space,ℂ), TimeOrdered G ∧
      (⇑G = fun y => F (y + (fun _ => v))) ∧
      Integrable (fun s => (T s).schwinger l G) P ∧
      (∫ s, (T s).schwinger l G ∂P) = ∫ s, (T s).schwinger l F ∂P := by
  obtain ⟨G,hG,hg,e⟩ := latticeLimit_translation N a β w Z l ha hz hn
    (fun φ => ∫ s, (T s).schwinger l φ ∂P) (fun φ hφ => (hL φ hφ).2) hF v
  exact ⟨G,hG,hg,(hL G hG).1,e⟩

end
end Paper.Reflection
