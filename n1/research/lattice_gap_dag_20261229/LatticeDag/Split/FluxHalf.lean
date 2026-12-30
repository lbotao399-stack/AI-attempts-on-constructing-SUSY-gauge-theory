import LatticeDag.Split.Separate
import LatticeDag.Split.Charges.Halves

/-!
# Two statements without their mirror clause

* `Energy.FluxFormulaHalf`: the labels of `J̄` are not chosen, they are the reflections of the labels of `J`. `fluxFormula_of_half` gives `FluxFormula`.
* `Decay.DilationFluxHalf`: the space `U` of bilinears contains `φ`; nothing is asked of `φ̄`. `dilationFlux_of_half` gives `DilationFlux` on `U + U*`. It is no leaf any more: `LinearDilation` is used instead (`Split/Charges/Dilation.lean`).
  The reflection carries the dilation of `u` to that of `u*` (`Dilates.mirror`). On `U ∩ U*` the two nilpotent maps agree, because two-point functions determine a label (`Split.pair_separates`).
-/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate
open MeasureTheory Filter Set Complex GoT GoT.Theory LatticeGap LatticeGap.Xi Function
open LatticeDag.FieldNodes LatticeDag.Xi LatticeDag.Split LatticeDag.Action LatticeDag.NameList

/-! ## The flux formula -/

namespace LatticeDag.Energy

variable {tr : Trajectory}

/-- **Leaf. Core.** `FluxFormula` without the choice of the labels `Ub` of `J̄`: here `J̄` is the reflection of `J`, with the sign of the axis.
Source: `overlap_flux_fixed_period_dec30.md`, Theorem, and its proof: "the reflection maps one current to the other and conjugates the vector"; and on the names: "`n.Jb` is the reflection of `n.J`, with the spin
matrix and the sign of the axis in Bounds (21), as the condition `ListConditions` of the roadmap asks. Indeed `U_{i,N}` commutes with the reflections (Matching §1), and the vector of `J̄` is the conjugate one."
Convention: the index `α'` is the one carried over by `ρ`. So `Jb ν α' = -(sg ν • ρ (J ν α'))` is `Σ_β̇ S_{α'β̇} J̄_{νβ̇}` of the notes, with the fixed matrix `S = C γ_4` of Bounds (21), and `tm μ α α'` is the matrix
in this basis. A constant phase between the two bases goes into `κ i`. `MirrorNames.J` makes the same choice for the limit labels. -/
def FluxFormulaHalf (D : BoundsSplit.Notes tr) (n : Names) : Prop :=
  ∃ (κ : ℕ → ℂ) (C : ℝ) (U : ℕ → Fin 4 → Fin 2 → Label), (∀ i, ‖κ i‖ ≤ C) ∧ (∀ μ α, LabelLim (fun i => U i μ α) (n.J μ α)) ∧
    ∀ (μ : Fin 4) (α α' : Fin 2) (h g : Test), HasCompactSupport g → Plateau h g → ∀ᶠ i in atTop, ∀ (r e : ℝ), 0 < r →
      Tendsto (fun N => ratio (tr.size i N) (tr.β i N)) atTop (𝓝 r) → Tendsto (energy tr i) atTop (𝓝 e) →
        Tendsto (fun N => ∑ ν, D.R.corr i N ![-(sg ν • ρ (U i ν α')), U i μ α] ![partialT ν h, g]) atTop (𝓝 (κ i * e * tm μ α α' * ∫ x, g x))

theorem LabelLim.mirror {U : ℕ → Label} {V : Label} (h : LabelLim U V) (c : ℂ) : LabelLim (fun i => -(c • ρ (U i))) (-(c • ρ V)) := by
  obtain ⟨m, W, d, hd, e⟩ := h
  refine ⟨m, fun a => -(c • ρ (W a)), fun i a => conj (d i a), fun a => ?_, fun i => ?_⟩
  · simpa using (Complex.continuous_conj.tendsto 0).comp (hd a)
  · beta_reduce
    rw [e, map_add, map_sum, smul_add, neg_add, Finset.smul_sum, ← Finset.sum_neg_distrib]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => by rw [LinearMap.map_smulₛₗ, smul_neg, smul_comm])

/-- **The leaf `FluxFormula`**, from the half and the condition on the list of names. -/
theorem fluxFormula_of_half {D : BoundsSplit.Notes tr} {n : Names} (m : MirrorNames n) (h : FluxFormulaHalf D n) : FluxFormula D n := by
  obtain ⟨κ, C, U, a, b, c⟩ := h
  refine ⟨κ, C, U, fun i ν α => -(sg ν • ρ (U i ν α)), a, b, fun μ α => ?_, c⟩
  have := (b μ α).mirror (sg μ)
  rwa [m.J, smul_neg, neg_neg, smul_smul, sg_sq, one_smul] at this

end LatticeDag.Energy

open LatticeDag.Charges LatticeDag.WardLabels LatticeDag.Ordered

/-! ## The dilation current -/

namespace LatticeDag.Decay

/-- **No longer needed.** It was a leaf; now no final theorem has it as a hypothesis, `Flow.LinearDilation` is used in its place (`Split/Charges/Dilation.lean`). The text stays as a definition. `DilationFlux` without the clause `φ̄ ∈ U`: a space of bilinears that contains `φ` is enough.
Source: OA `overlap_supercharge_algebra_dec25.md` Lemma 3 (24) with `A = 1`, `b = 0`, and the proof of Theorem 3: "So $\Delta=3+n$ with $n^2=0$." -/
def DilationFluxHalf (P : Programme) : Prop :=
  ∀ s : Selection P.R, Surjective (P.limit s).read → EnergyZero (P.limit s).T → ∀ (q e : ℕ → ℕ) (ω : Word (P.limit s).T.L → ℂ), StrictMono q →
    StrictMono e → IsLimitA s q e ω → ∑ μ, (P.limit s).T.Θ μ μ = 0 → ∃ (U : Submodule ℂ (P.limit s).T.L) (n : Module.End ℂ (P.limit s).T.L),
      (P.limit s).T.φ ∈ U ∧ ∀ u ∈ U, u ∈ (P.limit s).T.dim 6 ∧ (P.limit s).T.par u = u ∧ n u ∈ U ∧ n (n u) = 0 ∧
        Dilates (P.limit s).T ω u ((3 : ℂ) • u + n u)

theorem theta_xT (ν : Fin 4) (f : Test) : theta (xT ν (theta f)) = (-sg ν) • xT ν f := by
  ext x
  rw [theta_apply, xT_apply, theta_apply, FieldNodes.flip_flip, map_mul, Complex.conj_conj, SchwartzMap.smul_apply, xT_apply, smul_eq_mul, ← mul_assoc]
  congr 1
  by_cases h : ν = 0
  · subst h
    have : FieldNodes.flip x 0 = -x 0 := by simp [FieldNodes.flip, e0]; ring
    rw [this]; simp [sg]
  · have : FieldNodes.flip x ν = x ν := by simp [FieldNodes.flip, e0, Ne.symm h, h]
    rw [this]; simp [sg, h]

theorem theta_smul (c : ℂ) (f : Test) : theta (c • f) = conj c • theta f := by
  ext x; simp [theta_apply]

/-- `Σ ∂_ν (x_ν g)` is not changed by the reflection. -/
theorem theta_euler (ν : Fin 4) (g : Test) : theta (partialT ν (xT ν (theta g))) = partialT ν (xT ν g) := by
  have h : xT ν (theta g) = theta ((-sg ν) • xT ν g) := by rw [← theta_xT, theta_theta]
  have e := map_smul (SchwartzMap.pderivCLM ℂ (EuclideanSpace.single ν (1 : ℝ))) (-sg ν) (xT ν g)
  change partialT ν ((-sg ν) • xT ν g) = (-sg ν) • partialT ν (xT ν g) at e
  rw [h, theta_partial, e, smul_smul, neg_mul_neg, sg_sq, one_smul]

/-- The test function of the stress tensor gets the product of two signs. -/
theorem theta_flow (μ ν : Fin 4) (F : Test) : theta (xT ν (partialT μ (theta F))) = (sg μ * sg ν) • xT ν (partialT μ F) := by
  have h : partialT μ (theta F) = theta ((-sg μ) • partialT μ F) := by rw [← theta_partial, theta_theta]
  rw [h, theta_xT, map_smul, smul_smul]
  congr 1; ring

section
variable {T : Theory} {K : Ker T.L} {ω : Word T.L → ℂ}

/-- **The reflected dilation.** -/
theorem Dilates.mirror (cl : Clauses T K) (r : Rep K ω) (ss : ∀ V, T.star (T.star V) = V) (ps : ∀ V, T.par (T.star V) = T.star (T.par V))
    (rf : ∀ w : Word T.L, SepA (tests w) → ω (mirrorW w) = conj (ω w)) (hΘ : ∀ μ ν, T.star (T.Θ μ ν) = (sg μ * sg ν) • T.Θ μ ν)
    {u Δ : T.L} (hu : T.par u = u) (d : Dilates T ω u Δ) : Dilates T ω (T.star u) (T.star Δ) := by
  intro v g h F s c k
  have rl := rules cl r
  have s' : SepA [theta g, theta h] := by
    have h1 := WardLabels.sepA_cons.1 s
    refine WardLabels.sepA_cons.2 ⟨theta_compact h1.1, fun f hf => ?_, WardLabels.sepA_cons.2 ⟨theta_compact (WardLabels.sepA_cons.1 h1.2.2).1, by simp, by simp [SepA]⟩⟩
    rw [List.mem_singleton] at hf; subst hf
    exact theta_disjoint (h1.2.1 h (by simp))
  have c' : Cut (theta g) (theta F) := by
    obtain ⟨cF, O, oO, sO, o⟩ := c
    exact ⟨theta_compact cF, FieldNodes.flip ⁻¹' O, oO.preimage FieldNodes.flip_continuous, fun x hx => sO (theta_supp hx), fun x hx => by rw [theta_apply, o _ hx, map_one]⟩
  have key := congrArg conj (d (T.star (T.par v)) (theta g) (theta h) (theta F) s' c' (theta_disjoint k))
  have b : back [(v, h)] = [(T.star (T.par v), theta h)] := by simp [back, mirrorW, parW]
  have tf (μ : Fin 4) (ν : Fin 4) (F g h : Test) (hc : Cut g F) (hs : SepA [g, h]) (hk : Disjoint (tsupport F) (tsupport h)) : SepA [xT ν (partialT μ F), g, h] := by
    have sub : tsupport (xT ν (partialT μ F)) ⊆ tsupport (partialT μ F) := xT_support ν _
    refine WardLabels.sepA_cons.2 ⟨hc.1.of_isClosed_subset (isClosed_tsupport _) (sub.trans (partial_support μ F)), fun f hf => ?_, hs⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact (hc.shell μ).mono_left sub
    · exact hk.mono_left (sub.trans (partial_support μ F))
  have lhs (μ ν : Fin 4) : conj (ω [(T.Θ μ ν, xT ν (partialT μ (theta F))), (u, theta g), (T.star (T.par v), theta h)]) =
      ω [(T.Θ μ ν, xT ν (partialT μ F)), (T.star u, g), (v, h)] := by
    have h1 : SepA (tests [(T.Θ μ ν, xT ν (partialT μ (theta F))), (u, theta g), (T.star (T.par v), theta h)]) := tf μ ν _ _ _ c' s' (theta_disjoint k)
    have h2 := sepA_mirror h1
    have t0 := tf μ ν _ _ _ c s k
    rw [← rf _ h1]
    have e : mirrorW [(T.Θ μ ν, xT ν (partialT μ (theta F))), (u, theta g), (T.star (T.par v), theta h)] =
        [(T.par v, h), (T.star u, g)] ++ [((sg μ * sg ν) • T.Θ μ ν, (sg μ * sg ν) • xT ν (partialT μ F))] := by
      simp [mirrorW, theta_theta, ss, hΘ, theta_flow]
    rw [e] at h2 ⊢
    rw [cyclic cl r _ _ _ h2]
    have e2 : parW [(T.par v, h), (T.star u, g)] = [(v, h), (T.star u, g)] := by simp [parW, Xi.par_par, ps, hu]
    rw [e2]
    have t1 : SepA (tests ([(T.Θ μ ν, xT ν (partialT μ F)), (v, h), (T.star u, g)])) := by
      refine sepA_perm ?_ t0
      exact List.Perm.cons _ (List.Perm.swap _ _ _)
    have t2 : SepA (tests ([] ++ (T.Θ μ ν, (sg μ * sg ν) • xT ν (partialT μ F)) :: [(v, h), (T.star u, g)])) := by
      refine sepA_perm ?_ h2
      simp only [tests, List.map_append, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
      exact (List.perm_append_singleton _ [h, g])
    have a1 := smul_label rl [] [(v, h), (T.star u, g)] (T.Θ μ ν) (sg μ * sg ν) _ t2
    have a2 := smul_test rl [] [(v, h), (T.star u, g)] (T.Θ μ ν) (sg μ * sg ν) (xT ν (partialT μ F)) t1
    have a3 := pass_even rl [(T.Θ μ ν, xT ν (partialT μ F))] [] v (T.star u) h g (by rw [ps, hu]) t1
    simp only [List.nil_append, List.singleton_append] at a1 a2 a3
    rw [a1, a2, a3, ← mul_assoc]
    have : sg μ * sg ν * (sg μ * sg ν) = 1 := by rw [mul_mul_mul_comm, sg_sq, sg_sq, one_mul]
    rw [this, one_mul]
  have front (X : T.L) (f : Test) (hf : SepA [theta f, theta h]) : conj (ω [(X, theta f), (T.star (T.par v), theta h)]) = ω [(T.star X, f), (v, h)] := by
    have := reflect_front cl r ss rf X f [(v, h)] (by rw [b]; exact hf)
    rwa [b] at this
  simp only [map_sum, map_add, map_neg] at key
  rw [Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => lhs μ ν, front _ _ s'] at key
  rw [key]
  congr 2
  refine Finset.sum_congr rfl fun ν _ => ?_
  have e : partialT ν (xT ν (theta g)) = theta (partialT ν (xT ν g)) := by rw [← theta_euler, theta_theta]
  have sub : tsupport (partialT ν (xT ν (theta g))) ⊆ tsupport (theta g) := (partial_support ν _).trans (xT_support ν _)
  have h1 := WardLabels.sepA_cons.1 s'
  rw [e] at sub ⊢
  exact front _ _ (WardLabels.sepA_cons.2 ⟨h1.1.of_isClosed_subset (isClosed_tsupport _) sub, fun f hf => (h1.2.1 f hf).mono_left sub, h1.2.2⟩)

/-- The dilation is linear in the field. -/
theorem Dilates.add (rl : Rules T SepA ω) {u u' Δ Δ' : T.L} (d : Dilates T ω u Δ) (d' : Dilates T ω u' Δ') : Dilates T ω (u + u') (Δ + Δ') := by
  intro v g h F s c k
  have sF (μ ν : Fin 4) : SepA (tests ([(T.Θ μ ν, xT ν (partialT μ F))] ++ (u, g) :: [(v, h)])) := by
    have sub : tsupport (xT ν (partialT μ F)) ⊆ tsupport (partialT μ F) := xT_support ν _
    refine WardLabels.sepA_cons.2 ⟨c.1.of_isClosed_subset (isClosed_tsupport _) (sub.trans (partial_support μ F)), fun f hf => ?_, s⟩
    simp only [List.map_cons, List.map_nil, List.append_eq, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact (c.shell μ).mono_left sub
    · exact k.mono_left (sub.trans (partial_support μ F))
  have sE (ν : Fin 4) : SepA (tests ([] ++ (u, partialT ν (xT ν g)) :: [(v, h)])) := by
    have sub : tsupport (partialT ν (xT ν g)) ⊆ tsupport g := (partial_support ν _).trans (xT_support ν _)
    have h1 := WardLabels.sepA_cons.1 s
    exact WardLabels.sepA_cons.2 ⟨h1.1.of_isClosed_subset (isClosed_tsupport _) sub, fun f hf => (h1.2.1 f hf).mono_left sub, h1.2.2⟩
  have a1 (μ ν) := add_label rl _ _ u u' g (sF μ ν)
  have a2 (ν) := add_label rl _ _ u u' _ (sE ν)
  have a3 := add_label rl [] [(v, h)] Δ Δ' g s
  simp only [List.nil_append, List.singleton_append] at a1 a2 a3
  simp only [a1, a2, a3, Finset.sum_add_distrib]
  rw [d v g h F s c k, d' v g h F s c k]; ring

/-- The variation is determined, if two-point functions separate the labels. -/
theorem Dilates.unique (rl : Rules T SepA ω) (sep : ∀ V : T.L, (∀ (W : T.L) (g h : Test), SepA [g, h] → ω [(V, g), (W, h)] = 0) → V = 0)
    {u Δ Δ' : T.L} (d : Dilates T ω u Δ) (d' : Dilates T ω u Δ') : Δ = Δ' := by
  refine sub_eq_zero.1 (sep _ fun v g h s => ?_)
  obtain ⟨F, c, k⟩ := WardLabels.cut_away s
  have e := (d v g h F s c (k h (by simp))).symm.trans (d' v g h F s c (k h (by simp)))
  have e := add_left_cancel e
  have a1 := add_label rl [] [(v, h)] Δ ((-1 : ℂ) • Δ') g s
  have a2 := smul_label rl [] [(v, h)] Δ' (-1) g s
  simp only [List.nil_append] at a1 a2
  rw [sub_eq_add_neg, ← neg_one_smul ℂ, a1, a2, e]; ring

/-- **The dilation on `U + U*`.** -/
theorem dilation_glue (cl : Clauses T K) (r : Rep K ω) (ss : ∀ V, T.star (T.star V) = V) (ps : ∀ V, T.par (T.star V) = T.star (T.par V))
    (rf : ∀ w : Word T.L, SepA (tests w) → ω (mirrorW w) = conj (ω w)) (hΘ : ∀ μ ν, T.star (T.Θ μ ν) = (sg μ * sg ν) • T.Θ μ ν)
    (sep : ∀ V : T.L, (∀ (W : T.L) (g h : Test), SepA [g, h] → ω [(V, g), (W, h)] = 0) → V = 0) {k : ℕ} (sd : ∀ V ∈ T.dim k, T.star V ∈ T.dim k)
    {U : Submodule ℂ T.L} {n : Module.End ℂ T.L}
    (H : ∀ u ∈ U, u ∈ T.dim k ∧ T.par u = u ∧ n u ∈ U ∧ n (n u) = 0 ∧ Dilates T ω u ((3 : ℂ) • u + n u)) :
    ∃ (W : Submodule ℂ T.L) (m : Module.End ℂ T.L), U ≤ W ∧ (∀ u ∈ U, T.star u ∈ W) ∧
      ∀ u ∈ W, u ∈ T.dim k ∧ T.par u = u ∧ m u ∈ W ∧ m (m u) = 0 ∧ Dilates T ω u ((3 : ℂ) • u + m u) := by
  have rl := rules cl r
  let U' : Submodule ℂ T.L := U.comap T.star
  let n' : Module.End ℂ T.L :=
    { toFun := fun V => T.star (n (T.star V)), map_add' := fun V W => by simp only [map_add]
      map_smul' := fun c V => by simp only [LinearMap.map_smulₛₗ, map_smul, Complex.conj_conj, RingHom.id_apply] }
  have H' : ∀ u ∈ U', u ∈ T.dim k ∧ T.par u = u ∧ n' u ∈ U' ∧ n' (n' u) = 0 ∧ Dilates T ω u ((3 : ℂ) • u + n' u) := by
    intro u hu
    obtain ⟨a, b, c, d, e⟩ := H (T.star u) hu
    refine ⟨by rw [← ss u]; exact sd _ a, by rw [← ss u, ps, b], ?_, ?_, ?_⟩
    · change T.star (T.star (n (T.star u))) ∈ U; rwa [ss]
    · change T.star (n (T.star (T.star (n (T.star u))))) = 0; rw [ss, d, map_zero]
    · have := e.mirror cl r ss ps rf hΘ b
      rw [map_add, LinearMap.map_smulₛₗ, ss] at this
      have c3 : conj (3 : ℂ) = 3 := Complex.conj_ofNat 3
      rwa [c3] at this
  let p : T.L →ₗ.[ℂ] T.L := ⟨U, n.comp U.subtype⟩
  let p' : T.L →ₗ.[ℂ] T.L := ⟨U', n'.comp U'.subtype⟩
  have ag : ∀ (x : p.domain) (y : p'.domain), (x : T.L) = y → p x = p' y := by
    rintro ⟨x, hx⟩ ⟨y, hy⟩ e
    obtain rfl : x = y := e
    exact add_left_cancel ((H x hx).2.2.2.2.unique rl sep (H' x hy).2.2.2.2)
  obtain ⟨m, hm⟩ := LinearMap.exists_extend (p.sup p' ag).toFun
  have m1 (u) (hu : u ∈ U) : m u = n u := by
    have h1 := LinearMap.congr_fun hm ⟨u, Submodule.mem_sup_left hu⟩
    have h2 := (p.left_le_sup p' ag).2 (x := ⟨u, hu⟩) (y := ⟨u, Submodule.mem_sup_left hu⟩) rfl
    exact h1.trans h2.symm
  have m2 (u) (hu : u ∈ U') : m u = n' u := by
    have h1 := LinearMap.congr_fun hm ⟨u, Submodule.mem_sup_right hu⟩
    have h2 := (p.right_le_sup p' ag).2 (x := ⟨u, hu⟩) (y := ⟨u, Submodule.mem_sup_right hu⟩) rfl
    exact h1.trans h2.symm
  refine ⟨U ⊔ U', m, le_sup_left, fun u hu => Submodule.mem_sup_right (by change T.star (T.star u) ∈ U; rwa [ss]), fun u hu => ?_⟩
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 hu
  obtain ⟨a1, a2, a3, a4, a5⟩ := H a ha
  obtain ⟨b1, b2, b3, b4, b5⟩ := H' b hb
  refine ⟨add_mem a1 b1, by rw [map_add, a2, b2], ?_, ?_, ?_⟩
  · rw [map_add, m1 a ha, m2 b hb]; exact Submodule.add_mem_sup a3 b3
  · rw [map_add, m1 a ha, m2 b hb, map_add, m1 _ a3, m2 _ b3, a4, b4, add_zero]
  · have := a5.add rl b5
    rw [map_add, m1 a ha, m2 b hb, smul_add, add_add_add_comm]
    exact this

end

/-- **The leaf `DilationFlux`**, from the half. -/
theorem dilationFlux_of_half {P : Programme} {E : Euclid P} (l : LatticeFacts P E) (c : ClosedLeaves) (chosen : Chosen P E) (words : SeparatedWords P E) (mir : Action.MirrorNames P)
    (h : DilationFluxHalf P) : DilationFlux P := by
  intro s su e0 q e ω hq he hω tr
  have B := built l c chosen s
  have cl := clauses (l.points s) (l.trans s) (l.rot s) (l.der s) B
  have r := rep_of_limit words s B hq he hω
  have r0 := OneMap.rep_omegaOf (kernelOf (E.G s) (P.limit s) B.onto)
  have same (w : Word (P.limit s).T.L) (hw : SepA (tests w)) : ω w = omegaOf (kernelOf (E.G s) (P.limit s) B.onto) w := by
    obtain ⟨k, u, rfl⟩ : ∃ (k : ℕ) (u : Fin k → (P.limit s).T.L × Test), w = List.ofFn u := ⟨_, w.get, (List.ofFn_get w).symm⟩
    have hs := (sepA_tests u).1 hw
    rw [r k u hs, r0 k u hs]
  have ss (V) : (P.limit s).T.star ((P.limit s).T.star V) = V := by
    obtain ⟨V, rfl⟩ := B.onto V
    rw [B.star, B.star]; exact (null_iff B _ _).1 ((l.refl s).star_star V)
  have ps (V) : (P.limit s).T.par ((P.limit s).T.star V) = (P.limit s).T.star ((P.limit s).T.par V) := by
    rw [← star_par_of_built (l.rot s) B V, Xi.par_par]
  have rf (w : Word (P.limit s).T.L) (hw : SepA (tests w)) : ω (mirrorW w) = conj (ω w) := by
    rw [same _ (sepA_mirror hw), same _ hw]; exact reflect_word (l.points s) (l.rot s) (l.refl s) B hw
  obtain ⟨U, n, hφ, H⟩ := h s su e0 q e ω hq he hω tr
  obtain ⟨W, m, le, st, HW⟩ := dilation_glue cl r ss ps rf (mir s e0).Θ (fun V => pair_separates (l.points s) (l.rot s) B r) (fun V hV => B.spaces.star_dim 6 V hV) H
  refine ⟨W, m, le hφ, ?_, HW⟩
  obtain ⟨c, c0, hc⟩ := (mir s e0).φ
  have := W.smul_mem c⁻¹ (st _ hφ)
  rwa [hc, smul_smul, inv_mul_cancel₀ c0, one_smul] at this

end LatticeDag.Decay
