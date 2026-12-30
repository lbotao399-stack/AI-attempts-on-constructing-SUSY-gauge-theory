import LatticeDag.Split.Fields.Alg
import Map.VacuumNonzero

/-!
# Limits of words of the fields of the notes, at one period
-/

noncomputable section
namespace LatticeDag.Split
open Filter Topology Function GoT LatticeGap LatticeGap.Xi Xi Compact BoundsSplit
open scoped ComplexConjugate

section vacuum
open XuGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU2GaugeMass

/-- `LatticeMap.vacuumNonzero` for a trajectory. -/
theorem vac_ne (tr : Trajectory) (i N : ℕ) : vac tr i N ≠ 0 := by
  unfold vac
  rcases (tr.m_nonneg i N).eq_or_lt with h | h
  · rw [← h]
    exact actualU2_original_denominator_nonzero ⟨tr.lattice i N, tr.a N, tr.a_pos N, tr.β i N, tr.β_nonneg i N⟩
  · intro h0
    have := actual_residual_denominator_positive (n := tr.size i N) (tr.β i N) (tr.m i N) (gauge_density_nonnegative _)
      (fun U hU => OriginalMeasure.vacuum_positive _ U (tr.lattice i N).even hU _ h) (identityConfig _) (identity_gauge_positive _)
    rw [h0] at this
    exact lt_irrefl _ this

end vacuum

variable {tr : Trajectory}

/-! ## Scaling -/

/-- The size of a test function. -/
def size (r : ℕ) (f : Test) : ℝ := (norms r).sup (schwartzSeminormFamily ℂ E4 ℂ) f + 1

theorem size_pos (r : ℕ) (f : Test) : 0 < size r f := by
  have := apply_nonneg ((norms r).sup (schwartzSeminormFamily ℂ E4 ℂ)) f
  unfold size; linarith

/-- The test function divided by its size. -/
def unitM (r : ℕ) (p : Mark) : Mark := (p.1, ((size r p.2)⁻¹ : ℂ) • p.2)

theorem supp_smul (c : ℂ) (f : Test) : tsupport (c • f) ⊆ tsupport f := closure_mono fun x hx h => hx (by simp [h])

theorem unitM_supp (r : ℕ) (p : Mark) : tsupport (unitM r p).2 ⊆ tsupport p.2 := supp_smul _ _

theorem unitM_norm (r : ℕ) (p : Mark) : ∀ j ≤ r, SchwartzMap.seminorm ℂ 0 j (unitM r p).2 ≤ 1 := fun j hj => by
  have h := size_pos r p.2
  rw [unitM, map_smul_eq_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg h.le, inv_mul_le_one₀ h]
  exact (le_norms hj _).trans (by unfold size; linarith)

theorem unitM_eq (r : ℕ) (p : Mark) : p = (p.1, (size r p.2 : ℂ) • (unitM r p).2) := by
  have h : (size r p.2 : ℂ) ≠ 0 := by exact_mod_cast (size_pos r p.2).ne'
  rw [unitM, smul_smul, mul_inv_cancel₀ h, one_smul]

/-- Words as in `UnitWord`, for all sizes. -/
structure GW (𝓥 : Finset Label) (k : ℕ) (ρ ε : ℝ) (w : Word) : Prop where
  len : w.length ≤ k
  label : ∀ p ∈ w, p.1 ∈ 𝓥
  supp : ∀ p ∈ w, tsupport p.2 ⊆ Metric.closedBall 0 ρ
  sep : w.Pairwise (Sep ε)

theorem GW.unit {𝓥 : Finset Label} {k : ℕ} {ρ ε : ℝ} {w : Word} (h : GW 𝓥 k ρ ε w) (r : ℕ) :
    UnitWord 𝓥 k r ε (Metric.closedBall 0 ρ) (w.map (unitM r)) where
  len := by simpa using h.len
  label p hp := by obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact h.label q hq
  supp p hp := by obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact (unitM_supp r q).trans (h.supp q hq)
  norm p hp := by obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp; exact unitM_norm r q
  sep := by
    rw [List.pairwise_map]
    exact h.sep.imp fun {p q} hpq x hx y hy => hpq x (unitM_supp r p hx) y (unitM_supp r q hy)

theorem wordVal_unit {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} (hz : ∀ i N V, IsLinearMap ℂ (z i N V)) (r i N : ℕ) (w : Word) :
    wordVal R z i N w = (w.map fun p => (size r p.2 : ℂ)).prod * wordVal R z i N (w.map (unitM r)) := by
  unfold wordVal
  rw [← expect_smul]
  congr 1
  induction w with
  | nil => funext U; simp [wordObs]
  | cons p w ih =>
    funext U
    have ih := congrFun ih U
    simp only [Pi.smul_apply] at ih
    simp only [wordObs, List.map_cons, List.prod_cons, Pi.smul_apply] at ih ⊢
    rw [ih]
    have e : R.smear i N p.1 p.2 U - algebraMap ℂ _ (z i N p.1 p.2) =
        (size r p.2 : ℂ) • (R.smear i N (unitM r p).1 (unitM r p).2 U - algebraMap ℂ _ (z i N (unitM r p).1 (unitM r p).2)) := by
      have e1 : R.smear i N p.1 p.2 = (size r p.2 : ℂ) • R.smear i N (unitM r p).1 (unitM r p).2 := by
        conv_lhs => rw [unitM_eq r p]
        exact smear_smul_right R i N _ _ _
      have e2 : z i N p.1 p.2 = (size r p.2 : ℂ) * z i N (unitM r p).1 (unitM r p).2 := by
        conv_lhs => rw [unitM_eq r p]
        exact (hz i N _).map_smul _ _
      rw [e1, e2, map_mul, smul_sub, Pi.smul_apply, Algebra.smul_def (size r p.2 : ℂ) (algebraMap _ _ _)]
    rw [e, smul_mul_assoc, mul_smul_comm, smul_smul]

theorem corrA_unit (R : Renormalization tr) (r i N : ℕ) (w : Word) :
    corrA R i N w = (w.map fun p => (size r p.2 : ℂ)).prod * corrA R i N (w.map (unitM r)) := by
  unfold corrA
  rw [← expect_smul]
  congr 1
  induction w with
  | nil => funext U; simp
  | cons p w ih =>
    funext U
    have ih := congrFun ih U
    simp only [Pi.smul_apply] at ih
    simp only [List.map_cons, List.prod_cons, Pi.smul_apply] at ih ⊢
    rw [ih]
    have e : R.field i N p.1 p.2 U = (size r p.2 : ℂ) • R.field i N (unitM r p).1 (unitM r p).2 U := by
      conv_lhs => rw [unitM_eq r p]
      rw [field_smul_right]; rfl
    rw [e, smul_mul_assoc, mul_smul_comm, smul_smul]

/-! ## Bounded words -/

/-- Finite sets of generating labels that are stable under the reflections. -/
structure Stable (D : Notes tr) (𝓥 : Finset Label) : Prop where
  gen : ∀ V ∈ 𝓥, V ∈ D.G
  refl : ∀ μ, ∀ V ∈ 𝓥, D.θ μ V ∈ 𝓥

theorem exists_stable {D : Notes tr} (hC : Conventions D) (s : Finset Label) (hs : ∀ V ∈ s, V ∈ D.G) : ∃ 𝓥, Stable D 𝓥 ∧ s ⊆ 𝓥 := by
  classical
  choose! 𝓦 h1 h2 h3 using hC.orbit
  refine ⟨s.biUnion 𝓦, ⟨fun V hV => ?_, fun μ V hV => ?_⟩, fun V hV => Finset.mem_biUnion.2 ⟨V, hV, h1 V (hs V hV)⟩⟩
  · obtain ⟨W, hW, h⟩ := Finset.mem_biUnion.1 hV; exact h2 W (hs W hW) V h
  · obtain ⟨W, hW, h⟩ := Finset.mem_biUnion.1 hV; exact Finset.mem_biUnion.2 ⟨W, hW, h3 W (hs W hW) μ V h⟩

variable {R : Renormalization tr} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes tr}

theorem gw_bdd (hA : Leaves R z D) {𝓥 : Finset Label} (h𝓥 : Stable D 𝓥) (k : ℕ) (ρ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, ∀ᶠ i in atTop, (∀ w, GW 𝓥 k ρ ε w → ∃ K, ∀ᶠ N in atTop, ‖wordVal D.R D.z i N w‖ ≤ K) ∧
      ∀ w, UnitWord 𝓥 k r ε (Metric.closedBall 0 ρ) w → Tendsto (fun N => wordVal R z i N w - wordVal D.R D.z i N w) atTop (𝓝 0) := by
  obtain ⟨K, r, hK, h⟩ := word_bounds hA.grid hA.conventions hA.translation hA.reflection hA.filled hA.mass 𝓥 h𝓥.gen h𝓥.refl k ρ ε hε
  obtain ⟨r', h'⟩ := hA.mass 𝓥 k ρ ε h𝓥.gen hε
  refine ⟨max r r', ?_⟩
  filter_upwards [h, h'] with i h h'
  constructor
  · intro w hw
    refine ⟨‖(w.map fun p => (size (max r r') p.2 : ℂ)).prod‖ * (K + 1), ?_⟩
    have hu := hw.unit (max r r')
    filter_upwards [h.1 _ (hu.mono (le_max_left _ _) subset_rfl), h' 1 one_pos] with N h1 h2
    rw [wordVal_unit (hA.conventions.linear) (max r r'), norm_mul]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    have h2 := h2 _ (hu.mono (le_max_right _ _) subset_rfl)
    have := norm_sub_le (wordVal R z i N (w.map (unitM (max r r')))) (wordVal R z i N (w.map (unitM (max r r'))) - wordVal D.R D.z i N (w.map (unitM (max r r'))))
    rw [sub_sub_cancel] at this
    linarith
  · intro w hw
    refine Metric.tendsto_atTop'.2 fun η hη => ?_
    obtain ⟨n, hn⟩ := eventually_atTop.1 (h' (η / 2) (half_pos hη))
    refine ⟨n, fun N hN => ?_⟩
    rw [dist_zero_right]
    linarith [hn N hN.le w (hw.mono (le_max_right _ _) subset_rfl)]

/-! ## The limit of a product of centered fields -/

/-- A limit of the words along an ultrafilter. -/
def L (D : Notes tr) (i : ℕ) (𝒰 : Ultrafilter ℕ) : FA →ₗ[ℂ] ℂ := limW (fun N => Wv D.R D.z i N) 𝒰

theorem L_lim {i : ℕ} {𝒢 : Set Word} (h : ∀ w ∈ 𝒢, ∃ K, ∀ᶠ N in atTop, ‖wordVal D.R D.z i N w‖ ≤ K) {𝒰 : Ultrafilter ℕ} (h𝒰 : (𝒰 : Filter ℕ) ≤ atTop) {a : FA} (ha : a ∈ spanW 𝒢) :
    Tendsto (fun N => Wv D.R D.z i N a) 𝒰 (𝓝 (L D i 𝒰 a)) := by
  refine lim_span (fun w hw => ?_) ha
  obtain ⟨K, hK⟩ := h w hw
  rw [L, limW_mon]
  exact ultra_lim (M := K) (h𝒰 (hK.mono fun N hN => by rwa [Wv_mon]))

/-- A list of elements that represent the marks up to constants. -/
def Rep (R : Renormalization tr) (z : ℕ → ℕ → Label → Test → ℂ) (𝓥 : Finset Label) (ps : List (FA × Mark)) : Prop :=
  ∀ p ∈ ps, p.1 ∈ single 𝓥 p.2.2 ∧ ∀ i N, ∃ c : ℂ, act R z i N p.1 = R.smear i N p.2.1 p.2.2 - c • 1

/-- Conditions on the tests of a word. -/
structure TW (k : ℕ) (ρ ε : ℝ) (fs : List Test) : Prop where
  len : fs.length ≤ k
  supp : ∀ f ∈ fs, tsupport f ⊆ Metric.closedBall 0 ρ
  sep : fs.Pairwise fun f g : Test => ∀ x ∈ tsupport f, ∀ y ∈ tsupport g, ε ≤ ‖x - y‖

theorem TW.sublist {k : ℕ} {ρ ε : ℝ} {fs gs : List Test} (h : TW k ρ ε fs) (s : gs.Sublist fs) : TW k ρ ε gs :=
  ⟨s.length_le.trans h.len, fun f hf => h.supp f (s.subset hf), h.sep.sublist s⟩

theorem TW.gw {𝓥 : Finset Label} {k : ℕ} {ρ ε : ℝ} {fs : List Test} (h : TW k ρ ε fs) {w : Word} (hw : w ∈ Choice 𝓥 fs) : GW 𝓥 k ρ ε w := by
  obtain ⟨rfl, hl⟩ := hw
  exact ⟨by simpa using h.len, hl, fun p hp => h.supp _ (List.mem_map_of_mem hp), by have := h.sep; rw [List.pairwise_map] at this; exact this⟩

theorem spanW_mono {𝒢 𝒢' : Set Word} (h : 𝒢 ⊆ 𝒢') : spanW 𝒢 ≤ spanW 𝒢' := Submodule.span_mono (Set.image_subset _ h)

theorem Rep.mem {𝓥 : Finset Label} {ps : List (FA × Mark)} (h : Rep R z 𝓥 ps) {𝒢 : Set Word} (h𝒢 : ∀ gs : List Test, gs.Sublist (ps.map fun p => p.2.2) → Choice 𝓥 gs ⊆ 𝒢)
    {s : List FA} (hs : s.Sublist (ps.map Prod.fst)) : s.prod ∈ spanW 𝒢 := by
  obtain ⟨qs, hq, rfl⟩ := List.sublist_map_iff.1 hs
  have := prod_choice (𝓥 := 𝓥) (qs.map fun p => (p.1, p.2.2)) fun p hp => by
    obtain ⟨q, hq', rfl⟩ := List.mem_map.1 hp
    exact (h q (hq.subset hq')).1
  rw [List.map_map, List.map_map] at this
  exact spanW_mono (h𝒢 _ (hq.map _)) this

/-- The product of the centered elements, for the limit. -/
def cent (l : FA →ₗ[ℂ] ℂ) (xs : List FA) : FA := (xs.map fun x => x - l x • 1).prod

theorem corr_lim (R' : Renormalization tr) (z') {i : ℕ} {𝒰 : Ultrafilter ℕ} {l : FA →ₗ[ℂ] ℂ} {𝓥 : Finset Label} {ps : List (FA × Mark)} (h : Rep R' z' 𝓥 ps)
    {𝒢 : Set Word} (h𝒢 : ∀ gs : List Test, gs.Sublist (ps.map fun p => p.2.2) → Choice 𝓥 gs ⊆ 𝒢)
    (hl : ∀ a ∈ spanW 𝒢, Tendsto (fun N => Wv R' z' i N a) 𝒰 (𝓝 (l a))) :
    Tendsto (fun N => corrA R' i N (ps.map Prod.snd)) 𝒰 (𝓝 (l (cent l (ps.map Prod.fst)))) := by
  have := prod_lim hl (ps.map Prod.fst) (fun x hx => by
    have := h.mem h𝒢 (List.singleton_sublist.2 hx); simpa using this) 1 fun s hs => by rw [one_mul]; exact h.mem h𝒢 hs
  simp only [one_mul] at this
  refine this.congr fun N => ?_
  rw [corrA_eq R' z' i N (vac_ne _ i N) ps fun p hp => (h p hp).2 i N, List.map_map]
  rfl

end LatticeDag.Split
