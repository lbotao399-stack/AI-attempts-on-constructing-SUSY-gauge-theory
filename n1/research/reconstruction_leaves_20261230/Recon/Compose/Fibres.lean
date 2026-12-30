import Recon.Stmt.Fibres

/-! # `SectorFibres` from its nodes -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology GoT.LineDeriv
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors

namespace Recon

/-- `SectorFibres` from the states at almost every label and the construction for one state. -/
theorem sectorFibres_of (se : StatesExist) (ss : StateSector) : SectorFibres := by
  refine fun T hL hR hF hr C hC => ?_
  obtain ⟨N, c, s, c0, ν, hν, st⟩ := se T hF hr C hC
  classical
  let F (a : C.Λ) : Sector T := if h : State N c s (ν a) then (ss T hL hR N c s (ν a) c0 h).choose else whole T
  have key : ∀ᵐ a ∂C.μ, NormFields (F a).theory ∧ (∀ l, vev (F a).theory l = ν a l) ∧
      (∀ V (A A' : SL2) (h h' : Test), A'.1 = A.1.map conj → (∀ x, h' (lorentz A x) = h x) →
        ∀ v : (F a).U.smooth, (F a).U.lor A ((F a).field V h v) =
          ((F a).field (T.rot (A, A') V) h' ⟨(F a).U.lor A v, PoincareRep.lor_mem v.2 A⟩ : (F a).H)) ∧
      ∀ V k h w, ‖((F a).U.energy k ((F a).field V h w) : (F a).H)‖ ≤
        c V k * (s V k).sup (schwartzSeminormFamily ℂ E4 ℂ) h * ‖((F a).U.energy (k + N V) w : (F a).H)‖ := by
    filter_upwards [st] with a h
    have e : F a = (ss T hL hR N c s (ν a) c0 h).choose := dif_pos h
    rw [e]
    exact (ss T hL hR N c s (ν a) c0 h).choose_spec
  refine ⟨F, fun l _ => ?_, key.mono fun a h => h.1, key.mono fun a h => h.2.2.1, fun V => ⟨N V, fun k => ⟨c V k, s V k, key.mono fun a h => h.2.2.2 V k⟩⟩⟩
  have e : (fun a => vev (F a).theory l) =ᵐ[C.μ] fun a => ν a l := key.mono fun a h => h.2.1 l
  obtain ⟨i, v⟩ := hν.2 l
  exact ⟨i.congr e.symm, fun E hE => (integral_congr_ae (ae_restrict_of_ae e)).trans (v E hE)⟩

/-- An isometric family that is continuous on a dense set is strongly continuous. -/
theorem strong_cont {X V H : Type} [TopologicalSpace X] [AddCommGroup V] [Module ℂ V] [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r : V →ₗ[ℂ] H}
    (hr : DenseRange r) (F : X → H ≃ₗᵢ[ℂ] H) (h : ∀ v, Continuous fun x => F x (r v)) (w : H) : Continuous fun x => F x w := by
  rw [Metric.continuous_iff']
  intro x ε ε0
  obtain ⟨v, hv⟩ := hr.exists_dist_lt w (by positivity : (0 : ℝ) < ε / 3)
  filter_upwards [Metric.continuous_iff'.1 (h v) x (ε / 3) (by positivity)] with y hy
  have a := (F y).dist_map w (r v)
  have b := (F x).dist_map w (r v)
  have := dist_triangle4 (F y w) (F y (r v)) (F x (r v)) (F x w)
  rw [dist_comm (F x (r v))] at this
  linarith

theorem stateSpace_of (sg : StateGroup) (wo : WordOrbit) (wt : WordTurn) : StateSpace := by
  intro T hL hR N c s ν _ st
  obtain ⟨K, m, reg⟩ := st.regular
  obtain ⟨H, i1, i2, i3, r, tra, lor, hr, ht, hl, add, cov⟩ := sg T N c s ν st
  have o := wo T K m ν reg H r hr
  let U : PoincareRep H :=
    { trans := tra, trans_add := add, lor := lor, covariant := cov
      trans_continuous := strong_cont hr.1 tra fun X => by simp only [← ht]; exact (o X).1.continuous
      lor_continuous := strong_cont hr.1 (fun A => lor A) fun X => by simp only [← hl]; exact wt T hL hR K m ν reg H r hr X }
  have mem (X) : r X ∈ U.smooth := by
    change ContDiff ℝ ∞ fun x => tra x (r X)
    simp only [← ht]; exact (o X).1
  refine ⟨H, i1, i2, i3, U, r.codRestrict U.smooth mem, fun X Y => hr.2 X Y, ?_, ht, hl, fun μ X => ?_⟩
  · refine hr.1.mono ?_
    rintro _ ⟨X, rfl⟩
    exact ⟨r.codRestrict U.smooth mem X, ⟨X, rfl⟩, rfl⟩
  · apply Subtype.ext
    rw [momentum_eq' U]
    change r (mom μ X) = pc μ • fderiv ℝ (fun x => tra x (r X)) 0 _
    simp only [← ht]
    exact ((o X).2 μ).symm
where momentum_eq' {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (U : PoincareRep H) {μ : Fin 4} : U.P μ = pc μ • U.gen (EuclideanSpace.single μ 1) := rfl

theorem stateSector_of (sp : StateSpace) (sf : StateField) (wd : WordsDense) (fr : FieldRules) : StateSector := by
  intro T hL hR N c s ν c0 st
  obtain ⟨K, m, reg⟩ := st.regular
  obtain ⟨H, i1, i2, i3, U, j, a1, a2, a3, a4, a5⟩ := sp T hL hR N c s ν c0 st
  have hj : IsSpace ν U j := ⟨a1, a2, a3, a4, a5⟩
  obtain ⟨φ, hφ⟩ := sf T N c s ν c0 st H U j hj
  obtain ⟨r1, r2, r3, r4⟩ := fr T N c s ν st H U j hj φ hφ
  let F : Sector T := { H := H, normed := i1, inner := i2, complete := i3, U := U, Ω := j (Finsupp.single [] 1), field := φ, Q := 0, Qb := 0 }
  have hw (l) : Sectors.word F l = j (Finsupp.single l 1) := by
    induction l with
    | nil => simp [Sectors.word, F]
    | cons p l ih =>
      have : Sectors.word F (p :: l) = φ p.1 p.2 (Sectors.word F l) := by simp [Sectors.word, F]
      rw [this, ih, hφ.word, op, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  have val (l) : ⟪(j (Finsupp.single [] 1) : H), (j (Finsupp.single l 1) : H)⟫_ℂ = ν l := by
    rw [a1, pair, Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
    simp [adj]
  have nf : NormFields F.theory :=
    { vacuum_norm := by
        have := val []
        rw [st.one, inner_self_eq_norm_sq_to_K] at this
        have e : ‖(j (Finsupp.single [] 1) : H)‖ ^ 2 = 1 := Complex.ofReal_injective (by simpa using this)
        exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 e
      vacuum_trans := fun x => by
        have := a3 x (Finsupp.single [] 1)
        rw [shift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, List.map_nil] at this
        exact this.symm
      field_bound := fun V => ⟨N V, fun k => ⟨c V k, s V k, fun h v => hφ.bound V k h v⟩⟩
      field_star := fun V h h' e v w => by
        obtain rfl : h' = Deriv.cj h := by ext x; exact e x
        exact r1 V h v w
      field_der := fun V μ h h' e => by
        obtain rfl : h' = ∂_{EuclideanSpace.single μ (1 : ℝ)} h := by ext x; exact e x
        exact r2 V μ h
      field_trans := fun V y h h' e v => by
        obtain rfl : h' = Deriv.tr y h := by
          ext x
          have := e (x - y)
          rw [sub_add_cancel] at this
          simpa using this
        exact r3 V y h v
      dense := by
        refine (wd T K m ν reg H U j hj).mono (Set.image_subset _ ?_)
        have : (cpt T).map j ≤ F.theory.localVectors := by
          rw [show cpt T = Submodule.span ℂ _ from Finsupp.supported_eq_span_single ℂ _, Submodule.map_span, Submodule.span_le]
          rintro _ ⟨_, ⟨l, hl, rfl⟩, rfl⟩
          exact Submodule.subset_span ⟨l, hl, (hw l).symm⟩
        exact this }
  refine ⟨F, nf, fun l => ?_, fun V A A' h h' eA e v => ?_, hφ.bound⟩
  · refine Eq.trans ?_ (val l)
    exact congrArg (fun w : U.smooth => ⟪(j (Finsupp.single [] 1) : H), (w : H)⟫_ℂ) (hw l)
  · obtain rfl : A' = Matrix.SpecialLinearGroup.map (starRingEnd ℂ) A := Subtype.ext eA
    obtain rfl : h' = GoT.pb A h := by
      ext x
      have := e (lorentz A⁻¹ x)
      have k : lorentz A (lorentz A⁻¹ x) = x := by have := lorentz_inv A⁻¹ x; rwa [inv_inv] at this
      rw [k] at this
      exact this
    exact r4 V A h v

/-- **`SectorFibres` from its nodes.** -/
theorem sectorFibres_of_nodes (se : StatesExist) (sg : StateGroup) (wo : WordOrbit) (wt : WordTurn) (sf : StateField) (wd : WordsDense)
    (fr : FieldRules) : SectorFibres :=
  sectorFibres_of se (stateSector_of (stateSpace_of sg wo wt) sf wd fr)

end Recon
