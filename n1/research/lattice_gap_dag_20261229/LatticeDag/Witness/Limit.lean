import LatticeDag.Witness.Baire
import LatticeDag.Witness.Tests
import LatticeDag.Witness.Corr
import LatticeDag.XiSymmetry

/-!
# The iterated limits of the lattice words exist

`SeparatedWords` says that the words come close to the integrals of the point functions. It does not say that a word converges at a fixed
period, which `IsLimitA` asks for. `exists_limitA`: along a thinner sequence of cutoffs all words converge. The words are bounded at a fixed
period, but only for each word alone. The theorem of Baire gives a bound for all test functions in fixed regions, and then countably many
words are enough.
-/

noncomputable section
open Filter Topology Function SchwartzMap Set GoT LatticeGap LatticeGap.Xi MeasureTheory
open LatticeDag LatticeDag.Xi LatticeDag.FieldNodes
namespace LatticeDag.ChargeWitness

instance : (uniformity Test).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
instance : CompleteSpace Test := XuGap.NativeSchwartz.test_complete E4

theorem Label_span : ∃ B : Set Label, B.Countable ∧ Submodule.span ℂ B = ⊤ := by
  have basis (n : ℕ) : ∃ B : Finset Label, Submodule.span ℂ (B : Set Label) = Label.dim n := by
    have := polyDim_finite n
    exact Module.Finite.iff_fg.mp inferInstance
  choose B hB using basis
  refine ⟨⋃ n, (B n : Set Label), Set.countable_iUnion fun n => (B n).countable_toSet, eq_top_iff.mpr fun V _ => ?_⟩
  obtain ⟨n, hn⟩ := label_exists_dim V
  rw [← hB n] at hn
  exact Submodule.span_mono (Set.subset_iUnion (fun n => (B n : Set Label)) n) hn

variable {P : Programme} {E : Euclid P}

theorem balls_compact (S : Finset ℕ) (m : ℕ) : IsCompact (balls S m) := by
  obtain ⟨ρ, h⟩ := balls_bounded S m
  exact (isCompact_closedBall 0 ρ).of_isClosed_subset (balls_closed S m) h

theorem sp_supp {k : ℕ} {S : Fin k → Finset ℕ} {m : ℕ} (hS : ∀ i j, i ≠ j → Disjoint (balls (S i) m) (balls (S j) m))
    {f : Fin k → Test} (hf : ∀ j, f j ∈ supp (balls (S j) m)) : Sp f := by
  have h j := (supp_iff (balls_closed (S j) m) (f j)).1 (hf j)
  exact ⟨fun j => (balls_compact (S j) m).of_isClosed_subset (isClosed_tsupport _) (h j), fun i j n => (hS i j n).mono (h i) (h j)⟩

/-- For large periods the words are bounded for all small test functions in fixed regions. -/
theorem nbhd_bound (sw : SeparatedWords P E) (s : Selection P.R) {k : ℕ} (V : Fin k → Label) (S : Fin k → Finset ℕ) (m : ℕ)
    (hS : ∀ i j, i ≠ j → Disjoint (balls (S i) m) (balls (S j) m)) :
    ∀ᶠ i in atTop, ∃ U ∈ 𝓝 (0 : Test), ∃ M : ℝ, ∀ᶠ N in atTop, ∀ f : Fin k → Test,
      (∀ j, f j ∈ supp (balls (S j) m) ∧ f j ∈ U) → ‖corrT P.R (s.p i) (s.c N) V f‖ ≤ M := by
  refine baire (fun j => supp (balls (S j) m)) (fun j => supp_closed _) (fun i N => corrT P.R (s.p i) (s.c N) V)
    (fun i N => corrT_continuous P.R _ _ V) fun f hf => ?_
  filter_upwards [sw s k V f (sp_supp hS hf) 1 one_pos] with i hi
  refine ⟨‖∫ x : Fin k → E4, E.G s k x V * ∏ j, f j (x j)‖ + 1, hi.mono fun N hN => ?_⟩
  rw [corrT_apply]
  have := norm_le_norm_add_norm_sub' (P.R.corr (s.p i) (s.c N) V f) (∫ x : Fin k → E4, E.G s k x V * ∏ j, f j (x j))
  linarith

/-- Along one sequence of cutoffs every separated word converges at all large periods. -/
theorem exists_cutoffs (sw : SeparatedWords P E) (s : Selection P.R) : ∃ e : ℕ → ℕ, StrictMono e ∧
    ∀ (k : ℕ) (V : Fin k → Label) (f : Fin k → Test), Sp f →
      ∀ᶠ i in atTop, ∃ l, Tendsto (fun N => P.R.corr (s.p i) (s.c (e N)) V f) atTop (𝓝 l) := by
  obtain ⟨B, Bc, hB⟩ := Label_span
  have ex (S : Finset ℕ) (m : ℕ) : ∃ T ⊆ (supp (balls S m) : Set Test), T.Countable ∧ ∀ s : Finset (ℕ × ℕ),
      ∀ f ∈ (supp (balls S m) : Set Test), ∀ δ > 0, ∃ t ∈ T, s.sup (schwartzSeminormFamily ℂ E4 ℂ) (f - t) < δ := by
    obtain ⟨ρ, h⟩ := balls_bounded S m
    exact Compact.separable ρ _ fun f hf => ((supp_iff (balls_closed S m) f).1 hf).trans h
  choose T hTD hTc hT using ex
  haveI : Countable B := Bc.to_subtype
  haveI (S m) : Countable (T S m) := (hTc S m).to_subtype
  let J := Σ (k : ℕ) (m : ℕ) (S : Fin k → Finset ℕ), (Fin k → B) × (∀ j, T (S j) m) × ℕ
  obtain ⟨e, he, hd⟩ := Compact.diag (J := J) fun N q =>
    P.R.corr (s.p q.2.2.2.2.2) (s.c N) (fun j => (q.2.2.2.1 j : Label)) fun j => (q.2.2.2.2.1 j : Test)
  refine ⟨e, he, fun k V f hf => ?_⟩
  refine Compact.multi_ind (P := fun V : Fin k → Label =>
    ∀ᶠ i in atTop, ∃ l, Tendsto (fun N => P.R.corr (s.p i) (s.c (e N)) V f) atTop (𝓝 l)) B hB ?_ ?_ ?_ ?_ V
  · intro V hV
    obtain ⟨m, S, hC, hS⟩ := separate (fun j => tsupport (f j)) (fun j => (hf.1 j).isCompact) hf.2
    filter_upwards [nbhd_bound sw s V S m hS] with i hi
    obtain ⟨U, hU, M, hb⟩ := hi
    refine converge (fun j => supp (balls (S j) m)) (fun j => T (S j) m) (fun j => hTD _ _) (fun j => hT _ _)
      (fun N => corrT P.R (s.p i) (s.c (e N)) V) hU (he.tendsto_atTop.eventually hb) (fun t ht => ?_) f
      fun j => (supp_iff (balls_closed _ _) _).2 (hC j)
    refine hd ⟨k, m, S, fun j => ⟨V j, hV j⟩, fun j => ⟨t j, ht j⟩, i⟩ ?_
    obtain ⟨u, δ, δ0, hu⟩ := ((schwartz_withSeminorms ℂ E4 ℂ).mem_nhds_iff 0 U).1 hU
    refine ⟨(δ⁻¹) ^ k * M * ∏ j, u.sup (schwartzSeminormFamily ℂ E4 ℂ) (t j), hb.mono fun N hN => ?_⟩
    exact scale (fun j => supp (balls (S j) m)) (corrT P.R (s.p i) (s.c N) V) _ δ0 (fun g hg => hN g fun j => ⟨(hg j).1, hu (by
      rw [Seminorm.mem_ball, sub_zero]; exact (hg j).2)⟩) t fun j => hTD _ _ (ht j)
  · intro V a
    refine Eventually.of_forall fun i => ⟨0, ?_⟩
    have z : ∀ N, P.R.corr (s.p i) (s.c (e N)) (update V a 0) f = 0 := fun N => by
      have := Compact.corr_smul_left P.R (s.p i) (s.c (e N)) V f a 0 0
      simpa using this
    simp only [z]; exact tendsto_const_nhds
  · intro V a x y hx hy
    filter_upwards [hx, hy] with i ⟨l, hl⟩ ⟨l', hl'⟩
    exact ⟨l + l', by simpa only [Compact.corr_add_left] using hl.add hl'⟩
  · intro V a c x hx
    filter_upwards [hx] with i ⟨l, hl⟩
    exact ⟨c * l, by simpa only [Compact.corr_smul_left] using hl.const_mul c⟩

/-- A small difference and convergence at each large period give the iterated limit. -/
theorem iterLim_of_conv {F : ℕ → ℕ → ℂ} {c : ℂ} (h : Tiny fun i N => F i N - c) (hc : ∀ᶠ i in atTop, ∃ l, Tendsto (F i) atTop (𝓝 l)) :
    IterLim F c := by
  classical
  refine ⟨fun i => if q : ∃ l, Tendsto (F i) atTop (𝓝 l) then q.choose else 0, hc.mono fun i hi => ?_, Metric.tendsto_nhds.2 fun ε ε0 => ?_⟩
  · beta_reduce; rw [dif_pos hi]; exact hi.choose_spec
  · filter_upwards [h _ (half_pos ε0), hc] with i hi q
    rw [dif_pos q, dist_eq_norm]
    exact (le_of_tendsto (q.choose_spec.sub_const c).norm (hi.mono fun _ h => h.le)).trans_lt (half_lt_self ε0)

/-- The integral of a kernel against a word, for every word. -/
def functional {L : Type} [AddCommGroup L] [Module ℂ L] (K : Ker L) (l : Word L) : ℂ :=
  ∫ x : Fin (List.equivSigmaTuple l).1 → E4, K _ x (fun j => ((List.equivSigmaTuple l).2 j).1) * ∏ j, ((List.equivSigmaTuple l).2 j).2 (x j)

theorem functional_ofFn {L : Type} [AddCommGroup L] [Module ℂ L] (K : Ker L) {k : ℕ} (w : Fin k → L × Test) :
    functional K (List.ofFn w) = ∫ x : Fin k → E4, K k x (fun j => (w j).1) * ∏ j, (w j).2 (x j) := by
  have e : List.equivSigmaTuple (List.ofFn w) = ⟨k, w⟩ := List.equivSigmaTuple.apply_symm_apply ⟨k, w⟩
  rw [functional, e]

/-- **The limit exists.** Words that are not separated get the value of the integral, whatever it is. -/
theorem exists_limitA (sw : SeparatedWords P E) (s : Selection P.R) (B : Built s.S (E.G s) (E.o s) (P.limit s)) :
    ∃ (e : ℕ → ℕ), StrictMono e ∧ IsLimitA s id e (functional (kernelOf (E.G s) (P.limit s) B.onto)) := by
  obtain ⟨e, he, hc⟩ := exists_cutoffs sw s
  refine ⟨e, he, fun l hl => ?_⟩
  obtain ⟨k, w, rfl⟩ : ∃ (k : ℕ) (w : Fin k → Label × Test), l = List.ofFn w := ⟨_, l.get, (List.ofFn_get l).symm⟩
  have hw := (sepA_tests w).1 hl
  rw [List.map_ofFn, functional_ofFn]
  have v : ∫ x : Fin k → E4, kernelOf (E.G s) (P.limit s) B.onto k x (fun j => (((fun p : Label × Test => ((P.limit s).read p.1, p.2)) ∘ w) j).1) *
      ∏ j, (((fun p : Label × Test => ((P.limit s).read p.1, p.2)) ∘ w) j).2 (x j) =
      ∫ x : Fin k → E4, E.G s k x (fun j => (w j).1) * ∏ j, (w j).2 (x j) := by
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    by_cases hx : Injective x
    · exact congrArg (· * _) (kernel_read B hx fun j => (w j).1)
    · have := prod_noninj hw hx
      simp only [Function.comp_apply, this, mul_zero]
  rw [v]
  have c : ∀ i N, corrA P.R (s.p (id i)) (s.c (e N)) (List.ofFn w) = P.R.corr (s.p i) (s.c (e N)) (fun j => (w j).1) fun j => (w j).2 :=
    fun i N => corrA_ofFn P.R _ _ (fun j => (w j).1) fun j => (w j).2
  simp only [c]
  exact iterLim_of_conv ((sw s k _ _ hw).sub strictMono_id he) (hc k _ _ hw)

end LatticeDag.ChargeWitness
