import WindowPeriods

/-! # One lattice sequence realizing the iterated limit

Each compact window has a common derivative order and bound in the
finite readings for all sufficiently large periods, subject to a lower
cutoff threshold that may depend on the period. A predetermined schedule
of minimum cutoffs is allowed. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option synthInstance.maxSize 16000
namespace Paper.Occupied
open Filter
open scoped Topology SchwartzMap
noncomputable section

section Diagonal
variable {ι : Type*} [Countable ι]

/-- Impose countably many eventual conditions on the same diagonal.
Only finitely many conditions are imposed at a given period. -/
private theorem diagonal_tail (b : ℕ → ℕ) (P : ι → ℕ → ℕ → Prop)
    (h : ∀ i, ∀ᶠ p in atTop, ∀ᶠ n in atTop, P i p n) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ (∀ p, b p ≤ d p) ∧
      ∀ i, ∀ᶠ p in atTop, ∀ n ≥ d p, P i p n := by
  classical
  obtain ⟨code,hc⟩ := exists_injective_nat ι
  have step (i : ι) (p : ℕ) :
      ∃ m : ℕ, (∀ᶠ n in atTop, P i p n) → ∀ n ≥ m, P i p n := by
    by_cases ha : ∀ᶠ n in atTop, P i p n
    · obtain ⟨m,hm⟩ := eventually_atTop.mp ha
      exact ⟨m,fun _ => hm⟩
    · exact ⟨0,fun he => (ha he).elim⟩
  choose m hm using step
  have hf (p : ℕ) : Set.Finite {i | code i ≤ p} :=
    (Set.finite_le_nat p).preimage hc.injOn
  choose c hc' using fun p => ((hf p).image (fun i => m i p)).bddAbove
  let e (p : ℕ) := max (b p) (c p)
  let d : ℕ → ℕ := Nat.rec (motive:=fun _ => ℕ) (e 0) (fun p v => max (v+1) (e (p+1)))
  have hd : StrictMono d := strictMono_nat_of_lt_succ fun p =>
    lt_of_lt_of_le (Nat.lt_succ_self (d p)) (le_max_left _ (e (p+1)))
  have he : ∀ p, e p ≤ d p
    | 0 => le_rfl
    | p+1 => le_max_right (d p + 1) _
  refine ⟨d,hd,fun p => (le_max_left _ _).trans (he p),fun i => ?_⟩
  filter_upwards [h i,eventually_ge_atTop (code i)] with p hp hi
  have hle : m i p ≤ c p := hc' p ⟨i,hi,rfl⟩
  exact fun n hn => hm i p hp n
    (hle.trans ((le_max_right _ _).trans ((he p).trans hn)))

variable (E : ι → Type*) [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
    [∀ i, FiniteDimensional ℝ (E i)]

/-- A common cutoff threshold approximates every limiting reading on
each compact window, uniformly over all cutoffs above that threshold.
The beginning of the period tail may depend on the test and tolerance. -/
theorem window_diagonal (b : ℕ → ℕ) (K : ∀ i, Set (E i)) (hK : ∀ i, IsCompact (K i))
    (L : ∀ i, ℕ → ℕ → (E i → ℂ) → ℂ) (W : ∀ i, ℕ → (E i → ℂ) → ℂ)
    (hL : ∀ i p n, WindowRegular (K i) (L i p n))
    (hcut : ∀ i (f : 𝓢(E i,ℂ)), tsupport f ⊆ K i →
      ∀ᶠ p in atTop, Tendsto (fun n => L i p n f) atTop (𝓝 (W i p f)))
    (htri : ∀ i, ∃ (m : ℕ) (C : ℝ), 0 < C ∧
      ∀ᶠ p in atTop, ∀ᶠ n in atTop,
        ∀ f : 𝓢(E i,ℂ), tsupport f ⊆ K i → ∀ D : ℝ, 0 ≤ D →
        (∀ j ≤ m, ∀ x ∈ K i, ‖iteratedFDeriv ℝ j f x‖ ≤ D) → ‖L i p n f‖ ≤ C * D) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ (∀ p, b p ≤ d p) ∧
      ∀ i (f : 𝓢(E i,ℂ)), tsupport f ⊆ K i → ∀ ε : ℝ, 0 < ε →
        ∀ᶠ p in atTop, ∀ n ≥ d p, dist (L i p n f) (W i p f) < ε := by
  classical
  choose m C hC ht using htri
  choose g hg hd using fun i => window_dense_tests (hK i) (m i)
  let B (i : ι) (p n : ℕ) := ∀ f : 𝓢(E i,ℂ), tsupport f ⊆ K i → ∀ D : ℝ, 0 ≤ D →
    (∀ j ≤ m i, ∀ x ∈ K i, ‖iteratedFDeriv ℝ j f x‖ ≤ D) → ‖L i p n f‖ ≤ C i * D
  let P (s : ι × ℕ) (p n : ℕ) := B s.1 p n ∧
    dist (L s.1 p n (g s.1 s.2)) (W s.1 p (g s.1 s.2)) < 1 / ((p:ℝ)+1)
  have hp (s : ι × ℕ) : ∀ᶠ p in atTop, ∀ᶠ n in atTop, P s p n := by
    filter_upwards [ht s.1,hcut s.1 _ (hg s.1 s.2)] with p h1 h2
    exact h1.and (Metric.tendsto_nhds.mp h2 _ (by positivity))
  obtain ⟨d,hmono,hb,h⟩ := diagonal_tail b P hp
  refine ⟨d,hmono,hb,fun i f hf ε hε => ?_⟩
  have hδ : 0 < ε/2/2 := half_pos (half_pos hε)
  obtain ⟨q,hq⟩ := hd i f hf _ (div_pos hδ (hC i))
  have hs : tsupport ⇑(f - g i q) ⊆ K i :=
    (tsupport_sub f (g i q)).trans (Set.union_subset hf (hg i q))
  have small (p n : ℕ) (hn : B i p n) :
      dist (L i p n f) (L i p n (g i q)) ≤ ε/2/2 := by
    rw [dist_eq_norm,← (hL i p n).sub f (g i q) hf (hg i q)]
    exact (hn _ hs _ (div_pos hδ (hC i)).le hq).trans_eq (mul_div_cancel₀ _ (hC i).ne')
  have he : ∀ᶠ p : ℕ in atTop, 1 / ((p:ℝ)+1) < ε/2 :=
    tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [h (i,q),hcut i _ hf,hcut i _ (hg i q),he] with p h1 h2 h3 h4
  have hw : dist (W i p (g i q)) (W i p f) ≤ ε/2/2 := by
    rw [dist_comm]
    apply le_of_tendsto (h2.dist h3)
    filter_upwards [eventually_ge_atTop (d p)] with n hn
    exact small p n (h1 n hn).1
  intro n hn
  obtain ⟨hB,hg'⟩ := h1 n hn
  refine (dist_triangle4 _ (L i p n (g i q)) (W i p (g i q)) _).trans_lt ?_
  have H := add_lt_add_of_lt_of_le (add_lt_add_of_le_of_lt (small p n hB) (hg'.trans h4)) hw
  exact H.trans_eq (by rw [add_right_comm,add_halves,add_halves])

end Diagonal

section Lattice
variable (N : ℕ → ℕ → ℕ+) (a β : ℕ → ℕ → ℝ) (w : ℕ → ℕ → SU2 → ℝ)
    (Z : ℕ → ℕ → Matrix Field Field ℂ)
    (W : ℕ → (k : ℕ) → (Fin k → Field) → ((Fin k → Space) → ℂ) → ℂ)
    (S : (k : ℕ) → (Fin k → Field) → ((Fin k → Space) → ℂ) → ℂ)

/-- The period index p can already run through the selected periods.
The same strictly increasing cutoff schedule realizes the prescribed
iterated limit for every mixed field column and every joint chart test. -/
theorem lattice_window_diagonal (b : ℕ → ℕ)
    (U : (k : ℕ) → Set (Fin k → Space)) (hU : ∀ k, IsOpen (U k))
    (hcut : ∀ k (l : Fin k → Field) (f : 𝓢(Fin k → Space,ℂ)),
      HasCompactSupport f → tsupport f ⊆ U k → ∀ᶠ p in atTop,
      Tendsto (fun n => latticeCorrelation (N:=N p n) (a p n) (β p n) (w p n) (Z p n) l f)
        atTop (𝓝 (W p k l f)))
    (hperiod : ∀ k (l : Fin k → Field) (f : 𝓢(Fin k → Space,ℂ)),
      HasCompactSupport f → tsupport f ⊆ U k →
      Tendsto (fun p => W p k l f) atTop (𝓝 (S k l f)))
    (htri : ∀ k (l : Fin k → Field) (K : Set (Fin k → Space)), IsCompact K → K ⊆ U k →
      ∃ (m : ℕ) (C : ℝ), 0 < C ∧ ∀ᶠ p in atTop, ∀ᶠ n in atTop,
        ∀ f : 𝓢(Fin k → Space,ℂ), tsupport f ⊆ K → ∀ D : ℝ, 0 ≤ D →
        (∀ j ≤ m, ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ D) →
        ‖latticeCorrelation (N:=N p n) (a p n) (β p n) (w p n) (Z p n) l f‖ ≤ C * D) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ (∀ p, b p ≤ d p) ∧
      ∀ k (l : Fin k → Field) (f : 𝓢(Fin k → Space,ℂ)),
        HasCompactSupport f → tsupport f ⊆ U k →
        Tendsto (fun p => latticeCorrelation (N:=N p (d p)) (a p (d p)) (β p (d p))
          (w p (d p)) (Z p (d p)) l f) atTop (𝓝 (S k l f)) := by
  classical
  let I := Σ k : ℕ, (Fin k → Field) × ℕ
  let E (i : I) := Fin i.1 → Space
  letI : ∀ k : ℕ, LocallyCompactSpace (U k) := fun k => (hU k).locallyCompactSpace
  let D (k : ℕ) := CompactExhaustion.choice (U k)
  let K (i : I) := Subtype.val '' (D i.1 i.2.2)
  have hK (i : I) : IsCompact (K i) := ((D i.1).isCompact i.2.2).image continuous_subtype_val
  have hs (i : I) : K i ⊆ U i.1 :=
    Set.image_subset_iff.mpr fun x _ => x.property
  let L (i : I) (p n : ℕ) := latticeCorrelation (N:=N p n)
    (a p n) (β p n) (w p n) (Z p n) i.2.1
  obtain ⟨d,hd,hb,h⟩ := window_diagonal E b K hK L (fun i p => W p i.1 i.2.1)
    (fun i p => lattice_window_regular (N p) (a p) (β p) (w p) (Z p) i.2.1 (K i))
    (fun i f ht => hcut i.1 i.2.1 f ((hK i).of_isClosed_subset (isClosed_tsupport _) ht)
      (ht.trans (hs i)))
    (fun i => htri i.1 i.2.1 _ (hK i) (hs i))
  refine ⟨d,hd,hb,fun k l f hf ht => ?_⟩
  have hc : IsCompact ((Subtype.val : U k → Fin k → Space) ⁻¹' tsupport f) := by
    rw [Subtype.isCompact_iff,Set.image_preimage_eq_of_subset]
    · exact hf
    · rwa [Subtype.range_coe]
  obtain ⟨r,hr⟩ := (D k).exists_superset_of_isCompact hc
  have hw : tsupport f ⊆ K ⟨k,l,r⟩ := fun x hx => ⟨⟨x,ht hx⟩,hr hx,rfl⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h ⟨k,l,r⟩ f hw _ (half_pos hε),
    Metric.tendsto_nhds.mp (hperiod k l f hf ht) _ (half_pos hε)] with p hp hq
  exact (dist_triangle _ (W p k l f) _).trans_lt
    ((add_lt_add (hp (d p) le_rfl) hq).trans_eq (add_halves _))

/-- Exact test class in Paper.SuperYangMills. The threshold b can enforce
spacing and inverse coupling inequalities depending on the period. -/
theorem lattice_timeOrdered_diagonal (b : ℕ → ℕ)
    (hcut : ∀ k (l : Fin k → Field) (f : 𝓢(Fin k → Space,ℂ)), TimeOrdered f →
      ∀ᶠ p in atTop, Tendsto (fun n => latticeCorrelation (N:=N p n)
        (a p n) (β p n) (w p n) (Z p n) l f) atTop (𝓝 (W p k l f)))
    (hperiod : ∀ k (l : Fin k → Field) (f : 𝓢(Fin k → Space,ℂ)), TimeOrdered f →
      Tendsto (fun p => W p k l f) atTop (𝓝 (S k l f)))
    (htri : ∀ k (l : Fin k → Field) (K : Set (Fin k → Space)), IsCompact K →
      K ⊆ {y | ∀ i j, i < j → y j 3 < y i 3} →
      ∃ (m : ℕ) (C : ℝ), 0 < C ∧ ∀ᶠ p in atTop, ∀ᶠ n in atTop,
        ∀ f : 𝓢(Fin k → Space,ℂ), tsupport f ⊆ K → ∀ D : ℝ, 0 ≤ D →
        (∀ j ≤ m, ∀ x ∈ K, ‖iteratedFDeriv ℝ j f x‖ ≤ D) →
        ‖latticeCorrelation (N:=N p n) (a p n) (β p n) (w p n) (Z p n) l f‖ ≤ C * D) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ (∀ p, b p ≤ d p) ∧
      ∀ k (l : Fin k → Field) (f : 𝓢(Fin k → Space,ℂ)), TimeOrdered f →
        Tendsto (fun p => latticeCorrelation (N:=N p (d p)) (a p (d p)) (β p (d p))
          (w p (d p)) (Z p (d p)) l f) atTop (𝓝 (S k l f)) := by
  let U (k : ℕ) := {y : Fin k → Space | ∀ i j, i < j → y j 3 < y i 3}
  have ho (k : ℕ) : IsOpen (U k) := by
    simp only [U,Set.setOf_forall]
    exact isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun j =>
      isOpen_iInter_of_finite fun _ =>
        isOpen_lt (show Continuous (fun y : Fin k → Space => y j 3) by fun_prop)
          (show Continuous (fun y : Fin k → Space => y i 3) by fun_prop)
  obtain ⟨d,hd,hb,h⟩ := lattice_window_diagonal N a β w Z W S b U ho
    (fun k l f hf hs => hcut k l f ⟨hf,hs⟩) (fun k l f hf hs => hperiod k l f ⟨hf,hs⟩) htri
  exact ⟨d,hd,hb,fun k l f hf => h k l f hf.1 hf.2⟩

end Lattice
end
end Paper.Occupied
