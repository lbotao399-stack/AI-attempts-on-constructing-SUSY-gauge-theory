import WindowJets
import ApproxLimit
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.ProperSpace

/-! # Simultaneous convergence of complex sample sums on compact windows

Use separability of the space of finite jets restricted to a compact
window. No completeness or countability instance is needed on the
space of smooth tests itself. -/
set_option autoImplicit false
namespace Paper.Occupied
open Filter TopologicalSpace
open scoped SchwartzMap Topology ContDiff
noncomputable section

section Dense
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

private theorem window_multilinear_finite (j : ℕ) :
    FiniteDimensional ℝ (E [×j]→L[ℝ] ℂ) := by
  induction j with
  | zero => exact (continuousMultilinearCurryFin0 ℝ E ℂ).symm.toLinearEquiv.finiteDimensional
  | succ j ih =>
    letI : FiniteDimensional ℝ (E [×j]→L[ℝ] ℂ) := ih
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (j+1) => E) ℂ).symm.toLinearEquiv.finiteDimensional

/-- For every compact window and every derivative order a countable family
of genuine tests approximates all tests with that support, in those jets. -/
theorem window_dense_tests {K : Set E} (hK : IsCompact K) (m : ℕ) :
    ∃ g : ℕ → 𝓢(E,ℂ), (∀ i, tsupport (g i) ⊆ K) ∧
      ∀ f : 𝓢(E,ℂ), tsupport f ⊆ K → ∀ ε : ℝ, 0 < ε →
      ∃ i, ∀ j ≤ m, ∀ x ∈ K, ‖iteratedFDeriv ℝ j (⇑f - ⇑(g i)) x‖ ≤ ε := by
  letI : CompactSpace K := isCompact_iff_compactSpace.mp hK
  letI : ∀ i : ℕ, FiniteDimensional ℝ (E [×i]→L[ℝ] ℂ) :=
    fun i => window_multilinear_finite i
  let D := {f : 𝓢(E,ℂ) // tsupport f ⊆ K}
  let J (f : D) : ∀ j : Fin (m+1), C(↥K,E [×j.val]→L[ℝ] ℂ) :=
    fun j => ⟨fun x => iteratedFDeriv ℝ j.val f.val x.val,
      (f.val.smooth j.val).continuous_iteratedFDeriv'.comp continuous_subtype_val⟩
  let z : D := ⟨0,by change tsupport (fun _ : E => (0:ℂ)) ⊆ K; simp⟩
  letI : Nonempty (Set.range J) := ⟨⟨J z,Set.mem_range_self z⟩⟩
  obtain ⟨v,hv⟩ := exists_dense_seq (Set.range J)
  choose u hu using fun n => (v n).property
  refine ⟨fun n => (u n).val,fun n => (u n).property,fun f hf ε hε => ?_⟩
  let d : D := ⟨f,hf⟩
  obtain ⟨n,hn⟩ := DenseRange.exists_dist_lt (f:=v) hv (⟨J d,Set.mem_range_self d⟩ : Set.range J) hε
  have ht : dist (J d) (J (u n)) ≤ ε := by
    rw [hu n]
    exact hn.le
  refine ⟨n,fun j hj x hx => ?_⟩
  let i : Fin (m+1) := ⟨j,Nat.lt_succ_of_le hj⟩
  have he : dist (J d i ⟨x,hx⟩) (J (u n) i ⟨x,hx⟩) ≤ ε :=
    (ContinuousMap.dist_apply_le_dist _).trans ((dist_le_pi_dist _ _ i).trans ht)
  rw [iteratedFDeriv_sub_apply (f.smooth j).contDiffAt
    ((u n).val.smooth j).contDiffAt, ← dist_eq_norm]
  exact he

variable (L : ℕ → (E → ℂ) → ℂ)

/-- A countable set of fixed probes approximates every test reading
uniformly in the cutoff. -/
theorem window_countable_probes {K : Set E} (hK : IsCompact K)
    (hL : ∀ n, WindowRegular K (L n))
    (hb : ∀ f : 𝓢(E,ℂ), tsupport f ⊆ K →
      ∃ C : ℝ, ∀ n, ‖L n f‖ ≤ C) :
    ∃ g : ℕ → 𝓢(E,ℂ), (∀ i, tsupport (g i) ⊆ K) ∧
      ∀ f : 𝓢(E,ℂ), tsupport f ⊆ K → ∀ ε : ℝ, 0 < ε →
      ∃ i, ∀ n, ‖L n f - L n (g i)‖ ≤ ε := by
  obtain ⟨m,C,hC,hm⟩ := window_finite_order L hK hL hb
  obtain ⟨g,hg,hd⟩ := window_dense_tests hK m
  refine ⟨g,hg,fun f hf ε hε => ?_⟩
  obtain ⟨i,hi⟩ := hd f hf _ (div_pos hε hC)
  have hs : tsupport ⇑(f - g i) ⊆ K :=
    (tsupport_sub f (g i)).trans (Set.union_subset hf (hg i))
  refine ⟨i,fun n => ?_⟩
  rw [← (hL n).sub f (g i) hf (hg i)]
  exact (hm _ hs _ (div_pos hε hC).le hi n).trans_eq (mul_div_cancel₀ _ hC.ne')

end Dense

variable {ι : Type*} [Countable ι]

private theorem window_scalar_subseq (v : ι → ℕ → ℂ)
    (hb : ∀ i, ∃ C : ℝ, ∀ n, ‖v i n‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ∃ z : ℂ, Tendsto (fun n => v i (φ n)) atTop (𝓝 z) := by
  choose C hC using hb
  let B (i : ι) := Metric.closedBall (0:ℂ) (C i)
  letI : ∀ i : ι, CompactSpace (B i) :=
    fun i => isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let w (n : ℕ) (i : ι) : B i :=
    ⟨v i n,by unfold B; rw [Metric.mem_closedBall,dist_zero_right]; exact hC i n⟩
  obtain ⟨z,φ,hφ,hz⟩ := CompactSpace.tendsto_subseq w
  refine ⟨φ,hφ,fun i => ⟨(z i).val,?_⟩⟩
  exact (continuous_subtype_val.comp (continuous_apply i)).continuousAt.tendsto.comp hz

variable (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)] (L : ∀ i, ℕ → (E i → ℂ) → ℂ)

/-- One subsequence for readings on a countable
family of compact windows and all smooth joint tests supported there.
The bound is allowed to depend on the individual test. -/
theorem window_joint_subsequence (K : ∀ i, Set (E i)) (hK : ∀ i, IsCompact (K i))
    (hL : ∀ i n, WindowRegular (K i) (L i n))
    (hb : ∀ i (f : 𝓢(E i,ℂ)), tsupport f ⊆ K i →
      ∃ C : ℝ, ∀ n, ‖L i n f‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i (f : 𝓢(E i,ℂ)), tsupport f ⊆ K i →
      ∃ z : ℂ, Tendsto (fun n => L i (φ n) f) atTop (𝓝 z) := by
  choose g hg hd using fun i => window_countable_probes (L i) (hK i) (hL i) (hb i)
  let v (p : ι × ℕ) (n : ℕ) := L p.1 n (g p.1 p.2)
  obtain ⟨φ,hφ,hw⟩ := window_scalar_subseq v (fun p => hb p.1 _ (hg p.1 p.2))
  refine ⟨φ,hφ,fun i f hf => approx_limit _ ?_⟩
  intro ε hε
  obtain ⟨j,hj⟩ := hd i f hf ε hε
  obtain ⟨z,hz⟩ := hw (i,j)
  exact ⟨_,z,hz,Eventually.of_forall fun n => hj (φ n)⟩


theorem window_bound_of_eventual {v : ℕ → ℂ}
    (hv : ∃ C : ℝ, ∀ᶠ n in atTop, ‖v n‖ ≤ C) :
    ∃ C : ℝ, ∀ n, ‖v n‖ ≤ C := by
  obtain ⟨C,hC⟩ := hv
  obtain ⟨N,hN⟩ := eventually_atTop.mp hC
  obtain ⟨D,hD⟩ := ((Finset.range N).finite_toSet.image (fun n => ‖v n‖)).bddAbove
  refine ⟨max C D,fun n => ?_⟩
  by_cases hn : N ≤ n
  · exact (hN n hn).trans (le_max_left _ _)
  · exact (hD ⟨n,Finset.mem_range.mpr (lt_of_not_ge hn),rfl⟩).trans (le_max_right _ _)

/-- A window can start at a later index than another one. Using max in
the original index makes each modification eventually the identity. -/
theorem window_eventual_subsequence (K : ∀ i, Set (E i)) (hK : ∀ i, IsCompact (K i))
    (hL : ∀ i, ∀ᶠ n in atTop, WindowRegular (K i) (L i n))
    (hb : ∀ i (f : 𝓢(E i,ℂ)), tsupport f ⊆ K i →
      ∃ C : ℝ, ∀ᶠ n in atTop, ‖L i n f‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i (f : 𝓢(E i,ℂ)), tsupport f ⊆ K i →
      ∃ z : ℂ, Tendsto (fun n => L i (φ n) f) atTop (𝓝 z) := by
  choose b h using fun i => eventually_atTop.mp (hL i)
  obtain ⟨φ,hφ,ht⟩ := window_joint_subsequence E (fun i n => L i (max n (b i))) K hK
    (fun i n => h i _ (le_max_right _ _)) (fun i f hf => by
      obtain ⟨C,hC⟩ := window_bound_of_eventual (hb i f hf)
      exact ⟨C,fun n => hC _⟩)
  refine ⟨φ,hφ,fun i f hf => ?_⟩
  obtain ⟨z,hz⟩ := ht i f hf
  refine ⟨z,hz.congr' ?_⟩
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_ge_atTop (b i))] with n hn
  rw [max_eq_left hn]

/-- Countably exhaust any open region. Each bound can start at a
different cutoff depending on the individual test. -/
theorem window_open_subsequence (U : ∀ i, Set (E i)) (hU : ∀ i, IsOpen (U i))
    (hL : ∀ i (K : Set (E i)), IsCompact K → K ⊆ U i → ∀ᶠ n in atTop, WindowRegular K (L i n))
    (hb : ∀ i (f : 𝓢(E i,ℂ)), HasCompactSupport f → tsupport f ⊆ U i →
      ∃ C : ℝ, ∀ᶠ n in atTop, ‖L i n f‖ ≤ C) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ i (f : 𝓢(E i,ℂ)), HasCompactSupport f → tsupport f ⊆ U i →
      ∃ z : ℂ, Tendsto (fun n => L i (φ n) f) atTop (𝓝 z) := by
  letI : ∀ i, LocallyCompactSpace (U i) := fun i => (hU i).locallyCompactSpace
  let D (i : ι) := CompactExhaustion.choice (U i)
  let K (p : ι × ℕ) := Subtype.val '' (D p.1 p.2)
  have hK (p : ι × ℕ) : IsCompact (K p) := ((D p.1).isCompact p.2).image continuous_subtype_val
  have hs (p : ι × ℕ) : K p ⊆ U p.1 :=
    Set.image_subset_iff.mpr fun x _ => x.property
  obtain ⟨φ,hφ,h⟩ := window_eventual_subsequence (fun p : ι × ℕ => E p.1)
    (fun p => L p.1) K hK (fun p => hL p.1 (K p) (hK p) (hs p))
    (fun p f ht => hb p.1 f ((hK p).of_isClosed_subset (isClosed_tsupport _) ht)
      (ht.trans (hs p)))
  refine ⟨φ,hφ,fun i f hf hs => ?_⟩
  have hc : IsCompact ((Subtype.val : U i → E i) ⁻¹' tsupport f) := by
    rw [Subtype.isCompact_iff,Set.image_preimage_eq_of_subset]
    · exact hf
    · rwa [Subtype.range_coe]
  obtain ⟨r,hr⟩ := (D i).exists_superset_of_isCompact hc
  exact h (i,r) f (fun x hx => ⟨⟨x,hs hx⟩,hr hx,rfl⟩)

end
end Paper.Occupied
