import LatticeGap.Xi.Nodes

/-!
# The nodes for `ξ ≠ 0` fit together

`xi_of_nodes` proves the node `Programme.XiNonzero`: `ξ ≠ 0` for each selection with zero vacuum energy.
`clauses_of_nodes` gives its hypothesis `clauses` from the nodes of `LatticeGap/Nodes.lean`.
-/

noncomputable section

open scoped BigOperators Topology SchwartzMap InnerProductSpace
open MeasureTheory Filter Complex Matrix GoT GoT.Theory

namespace LatticeGap.Xi

/-! ## Iterated limits -/

theorem IterLim.unique {F : ℕ → ℕ → ℂ} {c c' : ℂ} (h : IterLim F c) (h' : IterLim F c') : c = c' := by
  obtain ⟨b, hb, hc⟩ := h
  obtain ⟨b', hb', hc'⟩ := h'
  refine tendsto_nhds_unique hc (hc'.congr' ?_)
  filter_upwards [hb, hb'] with i h1 h2 using tendsto_nhds_unique h2 h1

theorem IterLim.add {F G : ℕ → ℕ → ℂ} {c c' : ℂ} (h : IterLim F c) (h' : IterLim G c') :
    IterLim (fun i N => F i N + G i N) (c + c') := by
  obtain ⟨b, hb, hc⟩ := h
  obtain ⟨b', hb', hc'⟩ := h'
  refine ⟨fun i => b i + b' i, ?_, hc.add hc'⟩
  filter_upwards [hb, hb'] with i h1 h2 using h1.add h2

theorem IterLim.sub {F : ℕ → ℕ → ℂ} {c : ℂ} (h : IterLim F c) {q e : ℕ → ℕ} (hq : StrictMono q)
    (he : StrictMono e) : IterLim (fun i N => F (q i) (e N)) c := by
  obtain ⟨b, hb, hc⟩ := h
  exact ⟨fun i => b (q i), (hq.tendsto_atTop.eventually hb).mono fun i h1 => h1.comp he.tendsto_atTop,
    hc.comp hq.tendsto_atTop⟩

/-- A lower bound for all large periods and all cutoffs passes to the limit. -/
theorem IterLim.le_re {F : ℕ → ℕ → ℂ} {c : ℂ} {b : ℝ} (h : IterLim F c)
    (hF : ∀ᶠ i in atTop, ∀ᶠ N in atTop, b ≤ (F i N).re) : b ≤ c.re := by
  obtain ⟨x, hx, hc⟩ := h
  refine ge_of_tendsto ((continuous_re.tendsto c).comp hc) ?_
  filter_upwards [hx, hF] with i h1 h2 using ge_of_tendsto ((continuous_re.tendsto _).comp h1) h2

/-! ## The composition -/

theorem Rules.smul {T : Theory} {dom : List Test → Prop} {ν : Word T.L → ℂ} (h : Rules T dom ν)
    (l₁ l₂ : Word T.L) (V : T.L) (c : ℂ) (f : Test) (hd : dom (tests (l₁ ++ (V, f) :: l₂))) :
    ν (l₁ ++ (c • V, f) :: l₂) = c * ν (l₁ ++ (V, f) :: l₂) := by
  have e : ∀ W : T.L, dom (tests (l₁ ++ (W, f) :: l₂)) := fun W => by
    simpa [tests] using hd
  have h0 := h.label l₁ l₂ 0 0 1 f (e 0)
  have h1 := h.label l₁ l₂ V 0 c f hd
  simp only [smul_zero, add_zero, one_mul] at h0 h1
  rw [h1]
  linear_combination -h0

theorem TimeOrdered.sepA {k : ℕ} {f : Fin k → Test} (h : TimeOrdered f) : SepA (List.ofFn f) := by
  refine ⟨fun g hg => ?_, ?_⟩
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.1 hg
    exact h.1 j
  · rw [List.pairwise_ofFn]
    intro i j hij
    rw [Set.disjoint_left]
    intro x hx hy
    exact lt_irrefl _ (h.2 i j hij x hx x hy)

variable {P : Programme}

/-- The limit of the words of A belongs to the operators of the limit theory. -/
theorem euclideanOf (tie : P.Tie) (s : Selection P.R) {q e : ℕ → ℕ} (hq : StrictMono q)
    (he : StrictMono e) {ω : Word (P.limit s).T.L → ℂ} (h : IsLimitA s q e ω) :
    EuclideanOf (P.limit s).T ω := by
  intro k V
  choose V' hV' using fun j => tie.onto s (V j)
  refine ⟨(P.limit s).W (k + 1) V', ?_, fun f hf => ?_⟩
  · have := tie.continues s (k + 1) V'
    simpa only [hV'] using this
  · rw [← tie.euclidean s k V' f hf]
    have h1 := h (List.ofFn fun j => (V' j, f j)) (by
      have := TimeOrdered.sepA hf
      simpa [tests, List.map_ofFn, Function.comp_def] using this)
    have h2 : IterLim (fun i N => (P.R.sub s.p s.c s.hp s.hc).corr i N V' f) (s.S (k + 1) V' f) := by
      obtain ⟨box, hbox⟩ := s.limit
      exact ⟨fun i => box i _ V' f, (hbox _ V' f hf).1, (hbox _ V' f hf).2⟩
    have h3 := h2.sub hq he
    simp only [List.map_ofFn, Function.comp_def, hV'] at h1
    refine h1.unique ?_
    convert h3 using 3 with i N
    simp only [corrA, List.map_ofFn, Function.comp_def]
    rfl

/-- **The notes' claim.** For each selection with zero vacuum energy the number is not zero. -/
theorem xi_of_nodes (X : Auxiliary P) (tie : P.Tie)
    (clauses : ∀ s, EnergyZero (P.limit s).T → LabelClauses (P.limit s).T ∧ Operators (P.limit s).T)
    (u15 : PairSaturation X) (u16 : PeriodicFunctional X) (u17 : AuxiliaryTransfer)
    (plus : PlusField X) (sym : EuclideanSymmetry P) (two : TwoPointIsXi) :
    P.XiNonzero := by
  rintro s e0 S ξ hS rfl
  obtain ⟨hl, ho⟩ := clauses s e0
  obtain ⟨q, e, ω, ν, r, hq, he, hω, hν, rules, per, r0, rlim, common, transfer⟩ := u16 s e0
  obtain ⟨ch, hch⟩ := sym s e0
  have vac := hch q e ω hq he hω
  have a := two _ hl ho ω (euclideanOf tie s hq he hω) vac.centered S 0 hS
  have b := u17 _ hl ho ω ν ch X.d r X.d_pos r0 rlim vac rules per common 0 a X.f X.g X.sep
  obtain ⟨z, V, -, hV, hA⟩ := plus s e0
  have c1 := transfer V hA X.f X.g X.sep
  have c2 := hν [(V, X.f), (V, X.g)] X.sep
  have value : ν [((P.limit s).read V, X.f), ((P.limit s).read V, X.g)] = 0 := by
    rw [hV]
    have s1 := rules.smul [] [(z • (P.limit s).T.φ, X.g)] (P.limit s).T.φ z X.f X.sep
    have s2 := rules.smul [((P.limit s).T.φ, X.f)] [] (P.limit s).T.φ z X.g X.sep
    simp only [List.nil_append, List.singleton_append] at s1 s2
    rw [s1, s2, b]
    simp
  have c3 := c1.add c2
  simp only [sub_add_cancel, List.map_cons, List.map_nil, value, add_zero] at c3
  obtain ⟨c, C, c0, low⟩ := u15
  have := c3.le_re (b := c) (by
    filter_upwards [(s.hp.comp hq).tendsto_atTop.eventually low] with i hi
    filter_upwards [(s.hc.comp he).tendsto_atTop.eventually hi] with N hN
    exact hN.2.1)
  simp only [zero_re] at this
  exact absurd this (not_le.2 c0)

/-- The clauses of the limit theory from the shared nodes, as in `LatticeGap/Root.lean`. -/
theorem clauses_of_nodes (fields : P.FieldOperators) (loc : P.GradedLocality)
    (lor : P.LorentzRestored) (susy : P.Supercharges) (mult : P.CurrentMultiplet)
    (anom : P.AnomalyNonzero) (stress : P.StressTranslates) (curl : P.Curl)
    (rotc : P.RotationsOnCohomology) (s : Selection P.R) (e0 : EnergyZero (P.limit s).T) :
    LabelClauses (P.limit s).T ∧ Operators (P.limit s).T :=
  ⟨⟨(fields s).1, (lor s e0).1, (susy s e0).1, mult s e0, anom s e0, curl s e0, rotc s e0⟩,
    ⟨(fields s).2, loc s e0, (lor s e0).2, (susy s e0).2, stress s e0⟩⟩

/-- `Final` with `XiNonzero` replaced by the nodes of `Xi/Nodes.lean`. -/
theorem final_of_split_nodes (X : Auxiliary P)
    (c1 : Compactness) (c2 : Disintegration) (c3 : SectorExpansion) (c4 : SectorContinuation)
    (u17 : AuxiliaryTransfer) (two : TwoPointIsXi)
    (u02 : P.VacuumNonzero) (u04 : P.UniformBounds)
    (tie : P.Tie) (null : P.NullFields)
    (fields : P.FieldOperators) (e0 : P.VacuumEnergyZero) (loc : P.GradedLocality)
    (lor : P.LorentzRestored) (susy : P.Supercharges) (mult : P.CurrentMultiplet)
    (anom : P.AnomalyNonzero) (stress : P.StressTranslates) (curl : P.Curl)
    (rotc : P.RotationsOnCohomology) (exp : P.Expansion) (ring : P.Ring)
    (all : P.FieldsInSectors)
    (u15 : PairSaturation X) (u16 : PeriodicFunctional X) (plus : PlusField X)
    (sym : EuclideanSymmetry P) : Final :=
  final_of_nodes P c1 c2 c3 c4 u02 u04 tie null fields e0 loc lor susy mult anom stress curl rotc
    exp ring (xi_of_nodes X tie (clauses_of_nodes fields loc lor susy mult anom stress curl rotc)
      u15 u16 u17 plus sym two) all

end LatticeGap.Xi

#print axioms LatticeGap.Xi.final_of_split_nodes
