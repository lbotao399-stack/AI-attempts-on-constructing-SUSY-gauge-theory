import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.ContinuousMapDense
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! # Multiplication by indicators on `L²`

`cut m S` is the multiplication by the indicator of `S` on `L²(X, m)`. The operators `cut m S` form a projection valued measure (`cut_symm`,
`cut_inter`, `cut_univ`, `cut_sum`). An operator that commutes with the multiplication by continuous functions commutes with
each `cut m S` (`cut_comm`). -/

noncomputable section

open scoped InnerProductSpace Topology ComplexConjugate ENNReal
open MeasureTheory Filter

namespace Recon.Spectral

variable {X : Type*} [MeasurableSpace X] {m : Measure X}

open Classical in
/-- Multiplication by the indicator of `S` (zero if `S` is not measurable). -/
def cut (m : Measure X) (S : Set X) : Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m :=
  if h : MeasurableSet S then
    LinearMap.mkContinuous
      { toFun := fun f => ((Lp.memLp f).indicator h).toLp _
        map_add' := fun f g => by
          rw [← MemLp.toLp_add, MemLp.toLp_eq_toLp_iff, ← Set.indicator_add']
          filter_upwards [Lp.coeFn_add f g] with x hx
          by_cases hs : x ∈ S
          · simpa [hs] using hx
          · simp [hs]
        map_smul' := fun c f => by
          rw [RingHom.id_apply, ← MemLp.toLp_const_smul, MemLp.toLp_eq_toLp_iff]
          filter_upwards [Lp.coeFn_smul c f] with x hx
          by_cases hs : x ∈ S <;> simp [hs, hx] } 1 fun f => by
      rw [one_mul]
      change ‖((Lp.memLp f).indicator h).toLp _‖ ≤ _
      rw [Lp.norm_toLp, Lp.norm_def]
      exact ENNReal.toReal_mono (Lp.eLpNorm_ne_top f) (eLpNorm_indicator_le _)
  else 0

theorem cut_ae {S : Set X} (h : MeasurableSet S) (f : Lp ℂ 2 m) : cut m S f =ᵐ[m] S.indicator f := by
  rw [cut, dif_pos h]
  exact ((Lp.memLp f).indicator h).coeFn_toLp

theorem cut_inter {S S' : Set X} (h : MeasurableSet S) (h' : MeasurableSet S') (f : Lp ℂ 2 m) :
    cut m S (cut m S' f) = cut m (S ∩ S') f := by
  apply Lp.ext
  filter_upwards [cut_ae h (cut m S' f), cut_ae h' f, cut_ae (h.inter h') f] with x a b c
  rw [a, c, ← Set.indicator_indicator]
  by_cases hs : x ∈ S <;> simp [hs, b]

theorem cut_univ (f : Lp ℂ 2 m) : cut m Set.univ f = f := by
  apply Lp.ext
  filter_upwards [cut_ae MeasurableSet.univ f] with x a
  simp [a]

theorem cut_symm {S : Set X} (h : MeasurableSet S) (f g : Lp ℂ 2 m) : ⟪g, cut m S f⟫_ℂ = ⟪cut m S g, f⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [cut_ae h f, cut_ae h g] with x a b
  rw [a, b]
  by_cases hs : x ∈ S <;> simp [hs]

theorem cut_empty (f : Lp ℂ 2 m) : cut m ∅ f = 0 := by
  apply Lp.ext
  filter_upwards [cut_ae MeasurableSet.empty f, Lp.coeFn_zero ℂ 2 m] with x a b
  rw [a, b, Set.indicator_empty, Pi.zero_apply]

theorem cut_union {S S' : Set X} (h : MeasurableSet S) (h' : MeasurableSet S') (d : Disjoint S S') (f : Lp ℂ 2 m) :
    cut m (S ∪ S') f = cut m S f + cut m S' f := by
  apply Lp.ext
  filter_upwards [cut_ae h f, cut_ae h' f, cut_ae (h.union h') f, Lp.coeFn_add (cut m S f) (cut m S' f)] with x a b c e
  rw [c, e, Pi.add_apply, a, b, Set.indicator_union_of_disjoint d]

theorem norm_sq (f : Lp ℂ 2 m) : ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂m := by
  have h : (⟪f, f⟫_ℂ) = ((∫ x, ‖f x‖ ^ 2 ∂m : ℝ) : ℂ) := by
    rw [L2.inner_def, ← integral_complex_ofReal]
    refine integral_congr_ae (.of_forall fun x => ?_)
    change ⟪f x, f x⟫_ℂ = _
    rw [inner_self_eq_norm_sq_to_K]; norm_cast
  rw [inner_self_eq_norm_sq_to_K] at h
  refine Complex.ofReal_injective (Eq.trans ?_ h)
  push_cast; rfl

theorem cut_norm {S : Set X} (h : MeasurableSet S) (f : Lp ℂ 2 m) : ‖cut m S f‖ ^ 2 = ∫ x in S, ‖f x‖ ^ 2 ∂m := by
  rw [norm_sq, ← integral_indicator h]
  refine integral_congr_ae ?_
  filter_upwards [cut_ae h f] with x a
  rw [a]
  by_cases hs : x ∈ S <;> simp [hs]

/-- Countable additivity in the strong sense. -/
theorem cut_sum {S : ℕ → Set X} (h : ∀ n, MeasurableSet (S n)) (d : Pairwise (Function.onFun Disjoint S)) (f : Lp ℂ 2 m) :
    HasSum (fun n => cut m (S n) f) (cut m (⋃ n, S n) f) := by
  have hU := MeasurableSet.iUnion h
  have hF (s : Finset ℕ) : MeasurableSet (⋃ n ∈ s, S n) := s.measurableSet_biUnion fun n _ => h n
  have fin (s : Finset ℕ) : ∑ n ∈ s, cut m (S n) f = cut m (⋃ n ∈ s, S n) f := by
    classical
    induction s using Finset.induction_on with
    | empty => simp [cut_empty]
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, ih, Finset.set_biUnion_insert, cut_union (h a) (hF s)]
      refine Set.disjoint_iUnion₂_right.2 fun n hn => d ?_
      rintro rfl; exact ha hn
  have int : Integrable (fun x => ‖f x‖ ^ 2) m := (Lp.memLp f).integrable_norm_pow two_ne_zero
  have num := hasSum_integral_iUnion h d int.integrableOn
  have key (s : Finset ℕ) : ‖∑ n ∈ s, cut m (S n) f - cut m (⋃ n, S n) f‖ ^ 2 =
      (∫ x in ⋃ n, S n, ‖f x‖ ^ 2 ∂m) - ∑ n ∈ s, ∫ x in S n, ‖f x‖ ^ 2 ∂m := by
    have sub : (⋃ n ∈ s, S n) ⊆ ⋃ n, S n := Set.iUnion₂_subset_iUnion _ _
    have hD := hU.diff (hF s)
    have e : cut m (⋃ n, S n) f = cut m (⋃ n ∈ s, S n) f + cut m ((⋃ n, S n) \ ⋃ n ∈ s, S n) f := by
      rw [← cut_union (hF s) hD Set.disjoint_sdiff_right, Set.union_diff_cancel sub]
    rw [fin, e, sub_add_cancel_left, norm_neg, cut_norm hD, integral_diff (hF s) int.integrableOn sub]
    congr 1
    exact integral_finset_biUnion s (fun n _ => h n) (fun i _ j _ hij => d hij) fun n _ => int.integrableOn
  have lim : Tendsto (fun s : Finset ℕ => ‖∑ n ∈ s, cut m (S n) f - cut m (⋃ n, S n) f‖ ^ 2) atTop (𝓝 0) := by
    simp only [key]
    have := (tendsto_const_nhds (x := ∫ x in ⋃ n, S n, ‖f x‖ ^ 2 ∂m)).sub num
    rwa [sub_self] at this
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  have := lim.sqrt
  simpa using this

variable [TopologicalSpace X] [CompactSpace X] [NormalSpace X] [BorelSpace X] [IsFiniteMeasure m] [m.WeaklyRegular]

/-- An operator that commutes with the continuous functions is the multiplication with its value on `1`. -/
theorem mult_of_comm (b : Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m) (g : Lp ℂ 2 m)
    (hb : ∀ f : C(X, ℂ), b (ContinuousMap.toLp 2 m ℂ f) =ᵐ[m] fun x => f x * g x) (f : Lp ℂ 2 m) : b f =ᵐ[m] fun x => f x * g x := by
  have hd := ContinuousMap.toLp_denseRange ℂ m ℂ (p := 2) (by norm_num)
  obtain ⟨u, hu, lu⟩ := mem_closure_iff_seq_limit.1 (hd f)
  choose k hk using hu
  obtain ⟨n1, m1, l1⟩ := (tendstoInMeasure_of_tendsto_Lp lu).exists_seq_tendsto_ae
  have lb : Tendsto (fun n => b (u (n1 n))) atTop (𝓝 (b f)) := (b.continuous.tendsto f).comp (lu.comp m1.tendsto_atTop)
  obtain ⟨n2, m2, l2⟩ := (tendstoInMeasure_of_tendsto_Lp lb).exists_seq_tendsto_ae
  have a1 : ∀ᵐ x ∂m, ∀ n, u n x = k n x := ae_all_iff.2 fun n => by
    rw [← hk n]; exact ContinuousMap.coeFn_toLp m _
  have a2 : ∀ᵐ x ∂m, ∀ n, b (u n) x = k n x * g x := ae_all_iff.2 fun n => by
    rw [← hk n]; exact hb _
  filter_upwards [l1, l2, a1, a2] with x h1 h2 h3 h4
  have := (h1.comp m2.tendsto_atTop).mul_const (g x)
  refine tendsto_nhds_unique h2 (this.congr fun n => ?_)
  simp only [Function.comp_apply, h3, h4]

theorem cut_comm (b : Lp ℂ 2 m →L[ℂ] Lp ℂ 2 m) (g : Lp ℂ 2 m)
    (hb : ∀ f : C(X, ℂ), b (ContinuousMap.toLp 2 m ℂ f) =ᵐ[m] fun x => f x * g x) {S : Set X} (h : MeasurableSet S) (f : Lp ℂ 2 m) :
    b (cut m S f) = cut m S (b f) := by
  apply Lp.ext
  filter_upwards [mult_of_comm b g hb f, mult_of_comm b g hb (cut m S f), cut_ae h f, cut_ae h (b f)] with x a1 a2 a3 a4
  rw [a2, a3, a4]
  by_cases hs : x ∈ S <;> simp [hs, a1]

end Recon.Spectral
