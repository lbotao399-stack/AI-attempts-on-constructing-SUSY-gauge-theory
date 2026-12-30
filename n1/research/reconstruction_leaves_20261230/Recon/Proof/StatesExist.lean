import Recon.Stmt.Fibres

/-! # A limit of states is a state, and `StatesExist` from the cells -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology GoT.LineDeriv
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors

namespace Recon.Fib

section limit
variable {T : Theory} {ι : Type} {f : Filter ι} [f.NeBot] {u : ι → Values T} {ν : Values T}

omit [f.NeBot] in
theorem pair_lim (h : ∀ l, Tendsto (fun i => u i l) f (𝓝 (ν l))) (Y X : Combo T) : Tendsto (fun i => pair (u i) Y X) f (𝓝 (pair ν Y X)) :=
  tendsto_finset_sum _ fun _ _ => tendsto_finset_sum _ fun _ _ => (h _).const_mul _

omit [f.NeBot] in
theorem sq_lim (h : ∀ l, Tendsto (fun i => u i l) f (𝓝 (ν l))) (X : Combo T) : Tendsto (fun i => sq (u i) X) f (𝓝 (sq ν X)) :=
  (continuous_re.tendsto _).comp (pair_lim h X X)

theorem regular_lim {K m} (h : ∀ l, Tendsto (fun i => u i l) f (𝓝 (ν l))) (r : ∀ i, Regular T K m (u i)) : Regular T K m ν where
  add_label l l' V V' g := tendsto_nhds_unique (h _) (((h _).add (h _)).congr fun i => ((r i).add_label l l' V V' g).symm)
  smul_label l l' c V g := tendsto_nhds_unique (h _) (((h _).const_mul c).congr fun i => ((r i).smul_label l l' c V g).symm)
  add_test l l' V g g' := tendsto_nhds_unique (h _) (((h _).add (h _)).congr fun i => ((r i).add_test l l' V g g').symm)
  smul_test l l' V c g := tendsto_nhds_unique (h _) (((h _).const_mul c).congr fun i => ((r i).smul_test l l' V c g).symm)
  bound l := le_of_tendsto (h l).norm (Eventually.of_forall fun i => (r i).bound l)

theorem state_lim {K m N c s} (h : ∀ l, Tendsto (fun i => u i l) f (𝓝 (ν l))) (r : ∀ i, Regular T K m (u i)) (st : ∀ i, State N c s (u i)) :
    State N c s ν where
  regular := ⟨K, m, regular_lim h r⟩
  one := tendsto_nhds_unique (h _) (tendsto_const_nhds.congr fun i => (st i).one.symm)
  symm X Y := tendsto_nhds_unique (pair_lim h Y X) (((continuous_conj.tendsto _).comp (pair_lim h X Y)).congr fun i => ((st i).symm X Y).symm)
  pos X := ge_of_tendsto (sq_lim h X) (Eventually.of_forall fun i => (st i).pos X)
  star V g X Y := tendsto_nhds_unique (pair_lim h _ _) ((pair_lim h _ _).congr fun i => ((st i).star V g X Y).symm)
  der V μ g X Y := tendsto_nhds_unique (pair_lim h _ _) (((pair_lim h _ _).const_mul _).congr fun i => ((st i).der V μ g X Y).symm)
  trans x X Y := tendsto_nhds_unique (pair_lim h _ _) ((pair_lim h _ _).congr fun i => ((st i).trans x X Y).symm)
  lor A X Y := tendsto_nhds_unique (pair_lim h _ _) ((pair_lim h _ _).congr fun i => ((st i).lor A X Y).symm)
  mono X := le_of_tendsto_of_tendsto' (sq_lim h _) (sq_lim h _) fun i => (st i).mono X
  momentum μ X := le_of_tendsto_of_tendsto' (sq_lim h _) (sq_lim h _) fun i => (st i).momentum μ X
  bound V k g X := le_of_tendsto_of_tendsto' (sq_lim h _) ((sq_lim h _).const_mul _) fun i => (st i).bound V k g X

end limit

/-! ## `StatesExist` from the cells -/

theorem cell_null {T : Theory} (C : Central T) {E : Set C.Λ} (hE : MeasurableSet E) (h : C.μ E = 0) (w : T.H) : ⟪(T.Ω : T.H), C.R E w⟫_ℂ = 0 := by
  have e : ⟪C.R E T.Ω, C.R E T.Ω⟫_ℂ = 0 := by
    rw [← C.symm E hE, C.mul E E hE hE, Set.inter_self, C.vacuum E hE, h]; simp
  rw [C.symm E hE, inner_self_eq_zero.1 e, inner_zero_left]

theorem statesExist_of (cl : CellLimit) (cs : CellState) : StatesExist := by
  classical
  intro T hF hr C hC
  haveI := C.prob
  obtain ⟨K, m, N, c, s, c0, st⟩ := cs T hF hr C hC
  obtain ⟨P, mP, nP, lim⟩ := cl C.Λ C.μ
  refine ⟨N, c, s, c0, ?_⟩
  let b (l : List (T.L × Test)) : ℝ := K (l.map Prod.fst) * (l.map fun p => (m (l.map Prod.fst)).sup (schwartzSeminormFamily ℂ E4 ℂ) p.2).prod
  have ex (a : C.Λ) (ha : ∀ n, C.μ (P n a) ≠ 0) (l) : ∃ z, Tendsto (fun n => cell C (P n a) l) (hyperfilter ℕ : Filter ℕ) (𝓝 z) := by
    have k := (isCompact_closedBall (0 : ℂ) (b l)).ultrafilter_le_nhds ((hyperfilter ℕ).map fun n => cell C (P n a) l)
      (by
        rw [le_principal_iff]
        exact Ultrafilter.mem_map.2 (univ_mem' fun n => mem_closedBall_zero_iff.2 ((st _ (mP n a) (ha n)).1.bound l)))
    exact ⟨k.choose, k.choose_spec.2⟩
  let ν (a : C.Λ) : Values T := fun l => if ha : ∀ n, C.μ (P n a) ≠ 0 then (ex a ha l).choose else 0
  have hν (a) (ha : ∀ n, C.μ (P n a) ≠ 0) (l) : Tendsto (fun n => cell C (P n a) l) (hyperfilter ℕ : Filter ℕ) (𝓝 (ν a l)) := by
    have : ν a l = (ex a ha l).choose := dif_pos ha
    rw [this]; exact (ex a ha l).choose_spec
  have hν0 (a) (ha : ¬ ∀ n, C.μ (P n a) ≠ 0) (l) : ν a l = 0 := dif_neg ha
  have K0 : ∀ l, 0 ≤ b l := fun l => by
    have := (st Set.univ MeasurableSet.univ (by simp)).1.bound l
    exact (norm_nonneg _).trans this
  refine ⟨ν, ⟨⟨K, m, fun a => ?_⟩, fun l => ?_⟩, nP.mono fun a ha => ?_⟩
  · by_cases ha : ∀ n, C.μ (P n a) ≠ 0
    · exact regular_lim (hν a ha) fun n => (st _ (mP n a) (ha n)).1
    · constructor <;> intros <;> simp only [hν0 a ha, add_zero, mul_zero, norm_zero]
      exact K0 _
  · obtain ⟨g, ig, vg, tg⟩ := lim (fun E => ⟪(T.Ω : T.H), C.R E (word (whole T) l : T.H)⟫_ℂ) (b l) (fun E hE => by
        by_cases h : C.μ E = 0
        · dsimp only; rw [cell_null C hE h, h]; simp
        · have p : 0 < (C.μ E).toReal := ENNReal.toReal_pos h (measure_ne_top _ _)
          have := (st E hE h).1.bound l
          rw [cell, norm_div, norm_real, Real.norm_of_nonneg p.le, div_le_iff₀ p] at this
          exact this)
      (fun E hE hd => (innerSL ℂ (T.Ω : T.H)).hasSum (C.union E hE hd _))
    have e : g =ᵐ[C.μ] fun a => ν a l := by
      filter_upwards [tg, nP] with a h ha
      exact tendsto_nhds_unique (h.mono_left (hyperfilter_le_cofinite.trans Nat.cofinite_eq_atTop.le)) (hν a ha l)
    exact ⟨ig.congr e, fun E hE => (integral_congr_ae (ae_restrict_of_ae e.symm)).trans (vg E hE)⟩
  · exact state_lim (hν a ha) (fun n => (st _ (mP n a) (ha n)).1) fun n => (st _ (mP n a) (ha n)).2


end Recon.Fib
