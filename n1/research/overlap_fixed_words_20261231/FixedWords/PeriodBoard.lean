import FixedWords.Filling
import Board.Period

/-! Fixed-period operator estimate. This specialization of Board.Period.val_le uses no filled-cell clause. -/

noncomputable section

open Filter Topology GoT LatticeGap Function MeasureTheory
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Compact

namespace FixedWords

open Filter Topology GoT LatticeGap Function LatticeDag LatticeDag.BoundsSplit LatticeDag.FieldNodes
open Board

variable {T : Type}

theorem period_bound {P : Programme} {z : ℕ → ℕ → Label → Test → ℂ} {D : Notes P.tr} (L : Basis P.R z D) (hT : SeamTranslation D) (hM : ManyFields D) [Finite T]
    {κ : T → Kind} {C : T → ℝ} {K : T → ℕ} {m : ℕ} (hm : 0 < m)
    (hcells : ∀ᶠ i in atTop, ∃ H : ℕ, P.tr.side i = 2 * H * (2 * m * D.a₀)) (h : Constants D (2 * m * D.a₀) κ C K)
    {c : Mark → Fin 4 → ℤ} {τ : (Fin 4 → ℤ) → T} {w : Word} (hw : Fits κ (2 * m * D.a₀) c τ w)
    (ho : TimeOrdered fun j => (w.get j).2) (s : Selection P.R) :
    ‖val s.S w‖ ≤ (w.map fun p => 2 * (κ (τ (c p))).A).prod := by
  classical
  haveI := Fintype.ofFinite T
  let 𝓛 : Finset Label := Finset.univ.biUnion fun t => (κ t).𝓥
  have h𝓛 : ∀ V ∈ 𝓛, V ∈ D.G := fun V hV => by obtain ⟨t, -, ht⟩ := Finset.mem_biUnion.1 hV; exact h.lab t V ht
  obtain ⟨ρ, ε, hε, hball, hsep⟩ := Compact.margin ho
  obtain ⟨r, hr⟩ := L.mass 𝓛 w.length ρ ε h𝓛 hε
  let t : Mark → ℝ := fun p => (norms r).sup (schwartzSeminormFamily ℂ E4 ℂ) p.2 + 1
  have t0 : ∀ p, 0 < t p := fun p => by have := apply_nonneg ((norms r).sup (schwartzSeminormFamily ℂ E4 ℂ)) p.2; simp only [t]; linarith
  let σ : Mark → Mark := scaleM fun p => ((t p)⁻¹ : ℝ)
  have σs : ∀ p, tsupport (σ p).2 ⊆ tsupport p.2 := fun p => closure_mono fun x hx h => hx (by
    show (((t p)⁻¹ : ℝ) : ℂ) • p.2 x = 0
    rw [show p.2 x = 0 from h, smul_zero])
  let A : Mark → ℝ := fun p => (κ (τ (c p))).A
  have A1 : ∀ p, 1 ≤ A p := fun p => h.one_le _
  have hunit : UnitWord 𝓛 w.length r ε (Metric.closedBall 0 ρ) (w.map σ) := by
    refine ⟨by simp, ?_, ?_, ?_, ?_⟩
    · intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact Finset.mem_biUnion.2 ⟨_, Finset.mem_univ _, hw.lab q hq⟩
    · intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      obtain ⟨j, rfl⟩ := List.get_of_mem hq
      exact (σs _).trans (hball j)
    · intro p hp; obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
      exact mem_unit rfl
    · rw [List.pairwise_map, List.pairwise_iff_get]
      intro j j' hj x hx y hy
      have := hsep j j' hj x (σs _ hx) y (σs _ hy)
      refine le_trans ?_ (PiLp.norm_apply_le (x - y) 0)
      rw [PiLp.sub_apply, Real.norm_eq_abs, le_abs]
      right; linarith
  obtain ⟨box, hbox⟩ := s.limit
  obtain ⟨h1, h2⟩ := hbox w.length (fun j => (w.get j).1) (fun j => (w.get j).2) ho
  refine le_of_tendsto h2.norm ?_
  filter_upwards [h1, s.hp.tendsto_atTop.eventually (period L.grid L.conventions hT L.reflection hM hm hcells h hw), s.hp.tendsto_atTop.eventually hr] with i h1 h3 h4
  let 𝒰 : Ultrafilter ℕ := Ultrafilter.of (map s.c atTop)
  have h𝒰 : (𝒰 : Filter ℕ) ≤ map s.c atTop := Ultrafilter.of_le _
  have h𝒰' : (𝒰 : Filter ℕ) ≤ atTop := h𝒰.trans s.hc.tendsto_atTop
  have h5 : Tendsto (fun N => corrW P.R (s.p i) N w) 𝒰 (𝓝 (box i w.length (fun j => (w.get j).1) fun j => (w.get j).2)) :=
    (tendsto_map'_iff.2 h1).mono_left h𝒰
  have key : ∀ η : ℝ, 0 < η → ‖box i w.length (fun j => (w.get j).1) fun j => (w.get j).2‖ ≤ (w.map fun p => 2 * (A p + t p * η)).prod := by
    intro η hη
    refine le_of_tendsto h5.norm ?_
    have h6 : ∀ᶠ N in (𝒰 : Filter ℕ), ∀ u ∈ w.sublists.toFinset, ‖wordVal P.R z (s.p i) N (u.map σ)‖ ≤ (u.map fun p => (t p)⁻¹ * A p + η).prod := by
      refine (Finset.eventually_all _).2 fun u hu => ?_
      have hu : u.Sublist w := List.mem_sublists.1 (List.mem_toFinset.1 hu)
      rcases eq_or_ne u [] with rfl | hne
      · exact Eventually.of_forall fun N => by simpa using wordVal_nil _ _ _ _
      · obtain ⟨g1, g2⟩ := h3 𝒰 h𝒰' u hu
        have g3 : Tendsto (fun N => wordVal D.R D.z (s.p i) N (u.map σ)) 𝒰 (𝓝 ((u.map fun p => (((t p)⁻¹ : ℝ) : ℂ)).prod * lim D 𝒰 (s.p i) u)) :=
          (g1.const_mul _).congr fun N => (wordVal_scale D.R (L.conventions.linear (s.p i) N) _ u).symm
        have g4 : Tendsto (fun N => wordVal P.R z (s.p i) N (u.map σ) - wordVal D.R D.z (s.p i) N (u.map σ)) 𝒰 (𝓝 0) := by
          rw [Metric.tendsto_nhds]
          intro e he
          filter_upwards [h𝒰' (h4 (e / 2) (by positivity))] with N hN
          rw [dist_zero_right]
          have := hN (u.map σ) (hunit.sublist (hu.map σ)); linarith
        have g5 := g4.add g3
        simp only [sub_add_cancel, zero_add] at g5
        refine (g5.norm.eventually (gt_mem_nhds ?_)).mono fun N hN => hN.le
        refine lt_of_le_of_lt ?_ (prod_lt_prod_add hη hne fun p _ => mul_nonneg (inv_nonneg.2 (t0 p).le) (zero_le_one.trans (A1 p)))
        rw [norm_mul]
        have e1 : ∀ v : Word, ‖(v.map fun p => (((t p)⁻¹ : ℝ) : ℂ)).prod‖ = (v.map fun p => (t p)⁻¹).prod := fun v => by
          induction v with
          | nil => simp
          | cons p v ih => rw [List.map_cons, List.prod_cons, norm_mul, ih, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (t0 p).le), List.map_cons, List.prod_cons]
        rw [e1, List.prod_map_mul]
        exact mul_le_mul_of_nonneg_left g2 (prod_nonneg' fun p _ => inv_nonneg.2 (t0 p).le)
    filter_upwards [h6] with N h6
    have g := corr_le_prod P.R z (s.p i) N σ (fun p => (t p)⁻¹ * A p + η) w
      (fun p _ => add_nonneg (mul_nonneg (inv_nonneg.2 (t0 p).le) (zero_le_one.trans (A1 p))) hη.le)
      fun u hu => h6 u (List.mem_toFinset.2 (List.mem_sublists.2 hu))
    rw [corrW_scale, norm_mul] at g
    have e2 : ∀ v : Word, (v.map t).prod * ‖(v.map fun p => (((t p)⁻¹ : ℝ) : ℂ)).prod‖ = 1 := fun v => by
      induction v with
      | nil => simp
      | cons p v ih =>
        rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons, norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.2 (t0 p).le)]
        calc _ = (t p * (t p)⁻¹) * ((v.map t).prod * ‖(v.map fun p => (((t p)⁻¹ : ℝ) : ℂ)).prod‖) := by ring
          _ = 1 := by rw [ih, mul_inv_cancel₀ (t0 p).ne', one_mul]
    have g' := mul_le_mul_of_nonneg_left g (prod_nonneg' (w := w) fun p _ => (t0 p).le)
    rw [← mul_assoc, e2, one_mul, ← List.prod_map_mul] at g'
    refine g'.trans_eq (congrArg _ (List.map_congr_left fun p _ => ?_))
    have := (t0 p).ne'
    field_simp; ring
  have hc : Continuous fun η : ℝ => (w.map fun p => 2 * (A p + t p * η)).prod := by
    clear * -
    induction w with
    | nil => simpa using continuous_const
    | cons p w ih => simp only [List.map_cons, List.prod_cons]; exact (by fun_prop : Continuous fun η : ℝ => 2 * (A p + t p * η)).mul ih
  have h7 := ge_of_tendsto ((hc.tendsto 0).mono_left nhdsWithin_le_nhds) (eventually_mem_nhdsWithin.mono key : ∀ᶠ η in 𝓝[>] (0 : ℝ), _)
  simpa using h7

end FixedWords

#print axioms FixedWords.period_bound
