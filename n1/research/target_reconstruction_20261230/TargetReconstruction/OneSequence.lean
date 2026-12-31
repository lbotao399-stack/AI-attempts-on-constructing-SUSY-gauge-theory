import TargetReconstruction.Statements
import Step16Prep.DiagonalSequence

/-!
# R9: one sequence

Proof of `OneSequence`. The diagonal choice and its extension from a countable dense set to all test functions are
`Step16Diagonal.diagonalCountable` and `Step16Diagonal.extendCountable` by Renko6626 (`overlap_step16_lean_20261230`). This file supplies the countable
dense sets of test functions with support in a compact set, a sequence of compact sets that exhausts `ordered k`, and the treatment of
properties that hold only for large `m`.
-/

namespace TargetReconstruction
open Filter Paper
open scoped Topology SchwartzMap
noncomputable section

/-! ## Test functions with support in a compact set -/

section Density
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The difference of two functions with support in a closed set has its support there. -/
theorem tsupport_sub_subset {K : Set E} (hK : IsClosed K) {f g : 𝓢(E, ℂ)} (hf : tsupport f ⊆ K) (hg : tsupport g ⊆ K) :
    tsupport (f - g : 𝓢(E, ℂ)) ⊆ K := by
  refine closure_minimal (fun x hx => ?_) hK
  by_contra h
  apply hx
  rw [sub_apply, image_eq_zero_of_notMem_tsupport fun h' => h (hf h'), image_eq_zero_of_notMem_tsupport fun h' => h (hg h'),
    sub_zero]

/-- On a bounded set the derivatives control the Schwartz seminorms of a function with support in the set. -/
theorem seminorm_le_of_support {K : Set E} {R : ℝ} (h1 : 1 ≤ R) (hR : ∀ x ∈ K, ‖x‖ ≤ R) (g : 𝓢(E, ℂ)) (hg : tsupport g ⊆ K)
    {k p n : ℕ} (hk : k ≤ p) {δ : ℝ} (hδ : 0 ≤ δ) (h : ∀ x ∈ K, ‖iteratedFDeriv ℝ n g x‖ ≤ δ) :
    SchwartzMap.seminorm ℂ k n g ≤ R^p * δ := by
  have hR0 : 0 ≤ R := zero_le_one.trans h1
  refine SchwartzMap.seminorm_le_bound ℂ k n g (by positivity) fun x => ?_
  by_cases hx : x ∈ K
  · have h2 : ‖x‖^k ≤ R^p := (pow_le_pow_left₀ (norm_nonneg x) (hR x hx) k).trans (pow_le_pow_right₀ h1 hk)
    exact mul_le_mul h2 (h x hx) (norm_nonneg _) (by positivity)
  · have h0 : iteratedFDeriv ℝ n g x = 0 := by
      by_contra hne
      exact hx (hg (support_iteratedFDeriv_subset n (Function.mem_support.2 hne)))
    rw [h0, norm_zero, mul_zero]
    positivity

/-- The derivative of order `n` on the set `K`, as a continuous function. -/
def jet (K : Set E) (f : 𝓢(E, ℂ)) (n : ℕ) : C(K, E [×n]→L[ℝ] ℂ) where
  toFun x := iteratedFDeriv ℝ n f x
  continuous_toFun := ((f.smooth ⊤).continuous_iteratedFDeriv (mod_cast le_top)).comp continuous_subtype_val

/-- The derivative of a difference is the difference of the derivatives. -/
theorem iteratedFDeriv_schwartz_sub (f g : 𝓢(E, ℂ)) (n : ℕ) (x : E) :
    iteratedFDeriv ℝ n (f - g : 𝓢(E, ℂ)) x = iteratedFDeriv ℝ n f x - iteratedFDeriv ℝ n g x := by
  have h : ((f - g : 𝓢(E, ℂ)) : E → ℂ) = (f : E → ℂ) - g := by
    ext y
    exact sub_apply f g y
  rw [h]
  exact iteratedFDeriv_sub_apply (((f.smooth ⊤).of_le (mod_cast le_top)).contDiffAt) (((g.smooth ⊤).of_le (mod_cast le_top)).contDiffAt)

variable [FiniteDimensional ℝ E]

/-- The multilinear maps on a finite-dimensional space are second countable. -/
theorem secondCountable_multilinear (n : ℕ) : SecondCountableTopology (E [×n]→L[ℝ] ℂ) := by
  have : FiniteDimensional ℝ (E [×n]→L[ℝ] ℂ) :=
    FiniteDimensional.of_injective
      (ContinuousMultilinearMap.toMultilinearMapLinear : (E [×n]→L[ℝ] ℂ) →ₗ[ℝ] MultilinearMap ℝ (fun _ : Fin n => E) ℂ)
      ContinuousMultilinearMap.toMultilinearMap_injective
  have : ProperSpace (E [×n]→L[ℝ] ℂ) := FiniteDimensional.proper_real _
  infer_instance

/-- A sequence of functions with support in the compact set `K` is dense, for all Schwartz seminorms, in the functions with support in `K`. -/
theorem exists_dense_seq (K : Set E) (hK : IsCompact K) :
    ∃ e : ℕ → 𝓢(E, ℂ), (∀ i, tsupport (e i) ⊆ K) ∧ ∀ f : 𝓢(E, ℂ), tsupport f ⊆ K → ∀ (s : Finset (ℕ × ℕ)) (ε : ℝ), 0 < ε →
      ∃ i, s.sup (schwartzSeminormFamily ℂ E ℂ) (f - e i) < ε := by
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hK
  haveI : ProperSpace E := FiniteDimensional.proper_real E
  haveI := fun n => secondCountable_multilinear (E := E) n
  -- The set of the sequences of derivatives is a subset of a second countable space.
  let A : Set (∀ n : ℕ, C(K, E [×n]→L[ℝ] ℂ)) := {y | ∃ f : 𝓢(E, ℂ), tsupport f ⊆ K ∧ jet K f = y}
  have h0 : tsupport ((0 : 𝓢(E, ℂ)) : E → ℂ) ⊆ K := by
    refine closure_minimal (fun x hx => ?_) hK.isClosed
    exact absurd (zero_apply (F := 𝓢(E, ℂ)) x) hx
  haveI : Nonempty A := ⟨⟨jet K 0, 0, h0, rfl⟩⟩
  have hseq : ∀ i, ∃ f : 𝓢(E, ℂ), tsupport f ⊆ K ∧ jet K f = (TopologicalSpace.denseSeq A i).1 :=
    fun i => (TopologicalSpace.denseSeq A i).2
  choose e he hje using hseq
  refine ⟨e, he, fun f hf s ε hε => ?_⟩
  obtain ⟨R', hR'⟩ := hK.isBounded.exists_norm_le
  let R := max R' 1
  have h1 : 1 ≤ R := le_max_right _ _
  have hR : ∀ x ∈ K, ‖x‖ ≤ R := fun x hx => (hR' x hx).trans (le_max_left _ _)
  let p := s.sup Prod.fst
  let N := s.sup Prod.snd + 1
  have hB : 0 < R^p := pow_pos (zero_lt_one.trans_le h1) p
  let δ := ε / 2 / R^p
  have hδ : 0 < δ := div_pos (half_pos hε) hB
  let U : Set A := {y | ∀ n ∈ Finset.range N, dist (y.1 n) (jet K f n) < δ}
  have hU : IsOpen U := by
    have : U = ⋂ n ∈ Finset.range N, {y : A | dist (y.1 n) (jet K f n) < δ} := by
      ext y
      simp only [U, Set.mem_setOf_eq, Set.mem_iInter]
    rw [this]
    exact isOpen_biInter_finset fun n _ =>
      isOpen_lt (((continuous_apply n).comp continuous_subtype_val).dist continuous_const) continuous_const
  have hne : U.Nonempty := ⟨⟨jet K f, f, hf, rfl⟩, fun n _ => by
    show dist (jet K f n) (jet K f n) < δ
    rwa [dist_self]⟩
  obtain ⟨i, hiU⟩ := (TopologicalSpace.denseRange_denseSeq A).exists_mem_open hU hne
  have hi : ∀ n ∈ Finset.range N, dist ((TopologicalSpace.denseSeq A i).1 n) (jet K f n) < δ := hiU
  refine ⟨i, lt_of_le_of_lt (Seminorm.finset_sup_apply_le (half_pos hε).le fun q hq => ?_) (half_lt_self hε)⟩
  have hq1 : q.1 ≤ p := Finset.le_sup (f := Prod.fst) hq
  have hq2 : q.2 < N := Nat.lt_succ_of_le (Finset.le_sup (f := Prod.snd) hq)
  have hd : ∀ x ∈ K, ‖iteratedFDeriv ℝ q.2 (f - e i : 𝓢(E, ℂ)) x‖ ≤ δ := by
    intro x hx
    have h2 : dist (jet K (e i) q.2) (jet K f q.2) < δ := by
      rw [hje i]
      exact hi q.2 (Finset.mem_range.2 hq2)
    have h3 := (ContinuousMap.dist_apply_le_dist (f := jet K (e i) q.2) (g := jet K f q.2) ⟨x, hx⟩).trans h2.le
    rw [dist_comm, dist_eq_norm] at h3
    rw [iteratedFDeriv_schwartz_sub]
    exact h3
  have h4 := seminorm_le_of_support h1 hR (f - e i) (tsupport_sub_subset hK.isClosed hf (he i)) hq1 hδ.le hd
  have h5 : R^p * δ = ε / 2 := by
    simp only [δ]
    field_simp
  rw [h5] at h4
  exact h4

end Density

/-! ## Configurations with decreasing times -/

/-- The set of configurations with decreasing times is open. -/
theorem isOpen_ordered (k : ℕ) : IsOpen (ordered k) := by
  have hc : ∀ j : Fin k, Continuous fun y : Fin k → Space => y j 3 := fun j => by fun_prop
  have : ordered k = ⋂ i : Fin k, ⋂ j : Fin k, ⋂ _ : i < j, {y | y j 3 < y i 3} := by
    ext y
    simp only [ordered, Set.mem_setOf_eq, Set.mem_iInter]
  rw [this]
  exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j => isOpen_iInter_of_finite fun _ => isOpen_lt (hc j) (hc i)

/-- A sequence of compact subsets of `ordered k` such that each compact subset lies in one of them. -/
theorem exists_exhaustion (k : ℕ) : ∃ K : ℕ → Set (Fin k → Space), (∀ j, IsCompact (K j) ∧ K j ⊆ ordered k) ∧
    ∀ T, IsCompact T → T ⊆ ordered k → ∃ j, T ⊆ K j := by
  haveI : LocallyCompactSpace (ordered k) := (isOpen_ordered k).locallyCompactSpace
  let K := CompactExhaustion.choice (ordered k)
  refine ⟨fun j => Subtype.val '' K j, fun j => ⟨(K.isCompact j).image continuous_subtype_val, ?_⟩, fun T hT hTo => ?_⟩
  · rintro _ ⟨y, _, rfl⟩
    exact y.2
  · obtain ⟨j, hj⟩ := K.exists_superset_of_isCompact
      (Topology.IsInducing.subtypeVal.isCompact_preimage' hT (by rwa [Subtype.range_coe]))
    exact ⟨j, fun x hx => ⟨⟨x, hTo hx⟩, hj hx, rfl⟩⟩

/-- A function with support in a compact subset of `ordered k` is a test function of the target. -/
theorem timeOrdered_of_subset {k : ℕ} {K : Set (Fin k → Space)} (hK : IsCompact K) (hO : K ⊆ ordered k) {f : 𝓢(Fin k → Space, ℂ)}
    (hf : tsupport f ⊆ K) : TimeOrdered f :=
  ⟨hK.of_isClosed_subset (isClosed_tsupport _) hf, hf.trans hO⟩

/-- The lattice correlation is linear in the test function. -/
theorem latticeCorrelation_sub {N : ℕ+} (a β : ℝ) (c : SU2 → ℝ) (Z : Matrix Paper.Field Paper.Field ℂ) {k : ℕ}
    (l : Fin k → Paper.Field) (f g : 𝓢(Fin k → Space, ℂ)) :
    latticeCorrelation (N := N) a β c Z l (f - g : 𝓢(Fin k → Space, ℂ)) =
      latticeCorrelation (N := N) a β c Z l f - latticeCorrelation (N := N) a β c Z l g := by
  unfold latticeCorrelation
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [sub_apply, mul_sub, sub_mul]

/-! ## The diagonal choice -/

/-- One cutoff for each period: the limits hold for a sequence of tests, `Good` holds at each period, and each property `P u` holds for large periods.
The inner limits and the properties `P u` are needed only for large `m`. -/
theorem exists_diagonal_nat {X : Type*} [PseudoMetricSpace X] (F : ℕ → ℕ → ℕ → X) (G : ℕ → ℕ → X) (L : ℕ → X)
    (hinner : ∀ j, ∀ᶠ m in atTop, Tendsto (fun n => F m n j) atTop (𝓝 (G m j)))
    (houter : ∀ j, Tendsto (fun m => G m j) atTop (𝓝 (L j)))
    (P : ℕ → ℕ → ℕ → Prop) (hP : ∀ u, ∀ᶠ m in atTop, ∀ᶠ n in atTop, P u m n)
    (Good : ℕ → ℕ → Prop) (hGood : ∀ m, ∀ᶠ n in atTop, Good m n) :
    ∃ cut : ℕ → ℕ, StrictMono cut ∧ (∀ m, Good m (cut m)) ∧ (∀ u, ∀ᶠ m in atTop, P u m (cut m)) ∧
      ∀ j, Tendsto (fun m => F m (cut m) j) atTop (𝓝 (L j)) := by
  classical
  let I : ℕ → ℕ → Prop := fun m j => Tendsto (fun n => F m n j) atTop (𝓝 (G m j))
  let F' : ℕ → ℕ → ℕ → X := fun m n j => if I m j then F m n j else L j
  let G' : ℕ → ℕ → X := fun m j => if I m j then G m j else L j
  let Q : ℕ → ℕ → Prop := fun m n => Good m n ∧ ∀ u ∈ Finset.range (m+1), (∀ᶠ n' in atTop, P u m n') → P u m n
  have h1 : ∀ m j, Tendsto (fun n => F' m n j) atTop (𝓝 (G' m j)) := by
    intro m j
    by_cases h : I m j
    · have e1 : G' m j = G m j := if_pos h
      have e2 : ∀ n, F m n j = F' m n j := fun n => (if_pos h).symm
      rw [e1]
      exact Tendsto.congr e2 h
    · have e1 : G' m j = L j := if_neg h
      have e2 : ∀ n, L j = F' m n j := fun n => (if_neg h).symm
      rw [e1]
      exact Tendsto.congr e2 tendsto_const_nhds
  have h2 : ∀ j, Tendsto (fun m => G' m j) atTop (𝓝 (L j)) := by
    intro j
    refine (houter j).congr' ?_
    filter_upwards [hinner j] with m hm
    exact (if_pos hm).symm
  have h3 : ∀ m, ∀ᶠ n in atTop, Q m n := by
    intro m
    refine (hGood m).and ((eventually_all_finset _).2 fun u _ => ?_)
    by_cases h : ∀ᶠ n' in atTop, P u m n'
    · exact h.mono fun n hn _ => hn
    · exact Eventually.of_forall fun n h' => absurd h' h
  obtain ⟨cut, hc, hg, -, ht⟩ := Step16Diagonal.diagonalCountable F' G' L h1 h2 (fun _ => 0) Q h3
  refine ⟨cut, hc, fun m => (hg m).2.1, fun u => ?_, fun j => ?_⟩
  · filter_upwards [hP u, eventually_ge_atTop u] with m hm hum
    exact (hg m).2.2 u (Finset.mem_range.2 (Nat.lt_succ_of_le hum)) hm
  · refine (ht j).congr' ?_
    filter_upwards [hinner j] with m hm
    exact if_pos hm

/-- The same for countable sets of tests and of properties. -/
theorem exists_diagonal {X J U : Type*} [PseudoMetricSpace X] [Countable J] [Nonempty J] [Countable U] [Nonempty U]
    (F : ℕ → ℕ → J → X) (G : ℕ → J → X) (L : J → X)
    (hinner : ∀ j, ∀ᶠ m in atTop, Tendsto (fun n => F m n j) atTop (𝓝 (G m j)))
    (houter : ∀ j, Tendsto (fun m => G m j) atTop (𝓝 (L j)))
    (P : U → ℕ → ℕ → Prop) (hP : ∀ u, ∀ᶠ m in atTop, ∀ᶠ n in atTop, P u m n)
    (Good : ℕ → ℕ → Prop) (hGood : ∀ m, ∀ᶠ n in atTop, Good m n) :
    ∃ cut : ℕ → ℕ, StrictMono cut ∧ (∀ m, Good m (cut m)) ∧ (∀ u, ∀ᶠ m in atTop, P u m (cut m)) ∧
      ∀ j, Tendsto (fun m => F m (cut m) j) atTop (𝓝 (L j)) := by
  obtain ⟨x, hx⟩ := exists_surjective_nat J
  obtain ⟨y, hy⟩ := exists_surjective_nat U
  obtain ⟨cut, hc, hg, hp, ht⟩ := exists_diagonal_nat (fun m n j => F m n (x j)) (fun m j => G m (x j)) (fun j => L (x j))
    (fun j => hinner (x j)) (fun j => houter (x j)) (fun u => P (y u)) (fun u => hP (y u)) Good hGood
  refine ⟨cut, hc, hg, fun u => ?_, fun j => ?_⟩
  · obtain ⟨i, rfl⟩ := hy u
    exact hp i
  · obtain ⟨i, rfl⟩ := hx j
    exact ht i

/-! ## The statement -/

/-- **R9.** Along one sequence of cutoffs the correlations have the iterated limits, for all test functions of the target. -/
theorem oneSequence : OneSequence := by
  intro c N a β Z S S' ha hβ hN hS hS' hbound
  choose K hK hKT using exists_exhaustion
  choose e he hed using fun k j => exists_dense_seq (K k j) (hK k j).1
  choose C s hCs using fun k (l : Fin k → Paper.Field) j => hbound k l (K k j) (hK k j).1 (hK k j).2
  let lat : ℕ → ℕ → ∀ k, (Fin k → Paper.Field) → 𝓢(Fin k → Space, ℂ) → ℂ := fun m n _ l f =>
    latticeCorrelation (N := N m n) (a m n) (β m n) c (Z m n) l f
  have lat_sub : ∀ m n k l (f g : 𝓢(Fin k → Space, ℂ)), lat m n k l (f - g) = lat m n k l f - lat m n k l g :=
    fun m n k l f g => latticeCorrelation_sub _ _ _ _ l f g
  have heT : ∀ k j i, TimeOrdered (e k j i) := fun k j i => timeOrdered_of_subset (hK k j).1 (hK k j).2 (he k j i)
  let Bound : (Σ k, (Fin k → Paper.Field) × ℕ) → ℕ → ℕ → Prop := fun t m n =>
    ∀ f : 𝓢(Fin t.1 → Space, ℂ), tsupport f ⊆ K t.1 t.2.2 →
      ‖lat m n t.1 t.2.1 f‖ ≤ C t.1 t.2.1 t.2.2 * (s t.1 t.2.1 t.2.2).sup (schwartzSeminormFamily ℂ (Fin t.1 → Space) ℂ) f
  let P : ℕ ⊕ (Σ k, (Fin k → Paper.Field) × ℕ) → ℕ → ℕ → Prop := Sum.elim (fun R m n => (R : ℝ) ≤ (N m n : ℝ) * a m n) Bound
  have hP : ∀ u, ∀ᶠ m in atTop, ∀ᶠ n in atTop, P u m n := by
    rintro (R | ⟨k, l, j⟩)
    · exact hN R
    · exact hCs k l j
  haveI : Nonempty (Σ k, (Fin k → Paper.Field) × ℕ × ℕ) := ⟨⟨0, Fin.elim0, 0, 0⟩⟩
  obtain ⟨cut, hc, hg, hp, ht⟩ := exists_diagonal
    (fun m n (t : Σ k, (Fin k → Paper.Field) × ℕ × ℕ) => lat m n t.1 t.2.1 (e t.1 t.2.2.1 t.2.2.2))
    (fun m t => S m t.1 t.2.1 (e t.1 t.2.2.1 t.2.2.2)) (fun t => S' t.1 t.2.1 (e t.1 t.2.2.1 t.2.2.2))
    (fun t => hS _ _ _ (heT _ _ _)) (fun t => hS' _ _ _ (heT _ _ _)) P hP
    (fun m n => dist (a m n) 0 < 1 / ((m:ℝ)+1) ∧ (m:ℝ) ≤ β m n)
    (fun m => ((Metric.tendsto_nhds.1 (ha m)) _ (by positivity)).and ((hβ m).eventually_ge_atTop _))
  refine ⟨cut, hc, ?_, ?_, ?_, fun k l f hf => ?_⟩
  · exact tendsto_iff_dist_tendsto_zero.2
      (squeeze_zero (fun _ => dist_nonneg) (fun m => (hg m).1.le) tendsto_one_div_add_atTop_nhds_zero_nat)
  · exact tendsto_atTop_mono (fun m => (hg m).2) tendsto_natCast_atTop_atTop
  · refine tendsto_atTop.2 fun R => ?_
    obtain ⟨r, hr⟩ := exists_nat_ge R
    exact (hp (Sum.inl r)).mono fun m hm => hr.trans hm
  · obtain ⟨j, hj⟩ := hKT k (tsupport f) hf.1 hf.2
    let p : 𝓢(Fin k → Space, ℂ) → ℝ := fun g => (s k l j).sup (schwartzSeminormFamily ℂ (Fin k → Space) ℂ) g
    have hdiff : ∀ m n, Bound ⟨k, l, j⟩ m n → ∀ (g : 𝓢(Fin k → Space, ℂ)) (i : ℕ), tsupport g ⊆ K k j →
        ‖lat m n k l g - lat m n k l (e k j i)‖ ≤ (|C k l j| + 1) * p (g - e k j i) := by
      intro m n hmn g i hgK
      rw [← lat_sub]
      refine (hmn _ (tsupport_sub_subset (hK k j).1.isClosed hgK (he k j i))).trans ?_
      exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) (apply_nonneg _ _)
    have key := Step16Diagonal.extendCountable (T := {g : 𝓢(Fin k → Space, ℂ) // tsupport g ⊆ K k j})
      (fun m g => lat m (cut m) k l g.1) (fun g => S' k l g.1) (fun i => ⟨e k j i, he k j i⟩)
      (fun _ => |C k l j| + 1) (fun g i => p (g.1 - e k j i)) (fun _ _ => True)
      (fun _ => by positivity)
      (fun g ε hε => by
        obtain ⟨i, hi⟩ := hed k j g.1 g.2 (s k l j) ε hε
        exact ⟨i, trivial, hi⟩)
      (fun g i _ => by
        filter_upwards [hp (Sum.inr ⟨k, l, j⟩)] with m hm
        rw [dist_eq_norm]
        exact hdiff m (cut m) hm g.1 i g.2)
      (fun g i _ => by
        have hgT : TimeOrdered g.1 := timeOrdered_of_subset (hK k j).1 (hK k j).2 g.2
        rw [dist_comm, dist_eq_norm]
        refine le_of_tendsto ((hS' k l g.1 hgT).sub (hS' k l _ (heT k j i))).norm ?_
        filter_upwards [hS k l g.1 hgT, hS k l _ (heT k j i), hCs k l j] with m h1 h2 h3
        exact le_of_tendsto (h1.sub h2).norm (h3.mono fun n hn => hdiff m n hn g.1 i g.2))
      (fun i => ht ⟨k, l, j, i⟩)
    exact key ⟨f, hj⟩

end
end TargetReconstruction
