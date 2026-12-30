import Recon.Proof.StatesExist

/-! # Every cell of positive measure gives a state -/

noncomputable section

open scoped ContDiff ComplexConjugate SchwartzMap InnerProductSpace Topology GoT.LineDeriv
open MeasureTheory Filter Complex GoT GoT.Theory LatticeGap LatticeDag LatticeDag.Sectors

namespace Recon.Fib

section
variable {T : Theory}

theorem adj_prod (hF : Fields T) (l' : List (T.L × Test)) (w : T.U.smooth) : ⟪(word (whole T) l' : T.H), (w : T.H)⟫_ℂ =
    ⟪(T.Ω : T.H), (((adj T l').map fun p => T.field p.1 p.2).prod w : T.H)⟫_ℂ := by
  induction l' generalizing w with
  | nil => simp [Sectors.word, adj]
  | cons p l' ih =>
    have := adjoint_left hF p.1 p.2 (Deriv.cj p.2) (fun x => rfl) (word (whole T) l') w
    have e : word (whole T) (p :: l') = T.field p.1 p.2 (word (whole T) l') := by simp [Sectors.word]
    rw [e]
    refine this.trans ((ih _).trans ?_)
    simp [adj]

theorem word_app (l' l : List (T.L × Test)) : word (whole T) (l' ++ l) = (l'.map fun p => T.field p.1 p.2).prod (word (whole T) l) := by
  simp [Sectors.word]

variable (C : Central T) {E : Set C.Λ} (hE : MeasurableSet E)

include hE

theorem R_inner (v w : T.H) : ⟪v, C.R E w⟫_ℂ = ⟪C.R E v, C.R E w⟫_ℂ := by
  rw [← C.symm E hE, C.mul E E hE hE, Set.inter_self]

/-- The scalar product that a cell gives. -/
theorem pair_cell (hF : Fields T) (Y X : Combo T) : pair (cell C E) Y X =
    ⟪C.R E (vec (whole T) Y : T.H), C.R E (vec (whole T) X : T.H)⟫_ℂ / ((C.μ E).toReal : ℂ) := by
  have k (l l') : cell C E (adj T l' ++ l) = ⟪(word (whole T) l' : T.H), C.R E (word (whole T) l : T.H)⟫_ℂ / ((C.μ E).toReal : ℂ) := by
    rw [cell, word_app, res_prod C hE]
    exact congrArg (· / _) (adj_prod hF l' (C.res hE (word (whole T) l))).symm
  rw [← R_inner C hE, pair]
  simp only [k, vec, Finsupp.linearCombination_apply, Finsupp.sum, Submodule.coe_sum, Submodule.coe_smul, map_sum, map_smul,
    inner_sum, sum_inner, inner_smul_left, inner_smul_right, Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
  ring

theorem sq_cell (hF : Fields T) (X : Combo T) : sq (cell C E) X = ‖(C.res hE (vec (whole T) X) : T.H)‖ ^ 2 / (C.μ E).toReal := by
  rw [Recon.sq, pair_cell C hE hF, inner_self_eq_norm_sq_to_K]
  norm_cast
  rw [Complex.div_ofReal_re]
  rfl

/-- The projections commute with the generators. -/
theorem res_gen (e : E4) (v : T.U.smooth) : C.res hE (T.U.gen e v) = T.U.gen e (C.res hE v) := by
  apply Subtype.ext
  have d := (ContDiff.differentiable (show ContDiff ℝ ∞ fun x => T.U.trans x v from v.2) (by simp)).differentiableAt (x := (0 : E4))
  have := (((C.R E).restrictScalars ℝ).hasFDerivAt.comp (0 : E4) d.hasFDerivAt).fderiv
  change C.R E (fderiv ℝ (fun x => T.U.trans x v) 0 e) = fderiv ℝ (fun x => T.U.trans x (C.R E v)) 0 e
  simp only [← C.trans E hE]
  exact (congrArg (fun L : E4 →L[ℝ] T.H => L e) this).symm

theorem res_P (μ : Fin 4) (v : T.U.smooth) : C.res hE (T.U.P μ v) = T.U.P μ (C.res hE v) := by
  rw [momentum_eq, LinearMap.smul_apply, LinearMap.smul_apply, ← res_gen C hE]
  exact Subtype.ext (map_smul (C.R E) _ _)

theorem res_energy (k : ℕ) (v : T.U.smooth) : C.res hE (T.U.energy k v) = T.U.energy k (C.res hE v) := by
  induction k generalizing v with
  | zero => simp [PoincareRep.energy]
  | succ k ih =>
    have e (w : T.U.smooth) : T.U.energy (k + 1) w = T.U.energy k ((1 + T.U.P 0) w) := by simp only [PoincareRep.energy, pow_succ]; rfl
    rw [e, e, ih]
    congr 1
    refine Subtype.ext ?_
    rw [LinearMap.add_apply, LinearMap.add_apply, ← res_P C hE]
    exact map_add (C.R E) _ _

omit hE in
theorem vec_mom (hF : Fields T) (μ : Fin 4) (X : Combo T) : vec (whole T) (mom μ X) = T.U.P μ (vec (whole T) X) := by
  have w (l : List (T.L × Test)) : vec (whole T) (momWord μ l) = T.U.P μ (word (whole T) l) := by
    induction l with
    | nil => rw [momWord, map_zero]; exact (momentum_vacuum hF μ).symm
    | cons p l ih =>
      have := LinearMap.congr_fun (momentum_field hF μ p.1 p.2) (word (whole T) l)
      simp only [LinearMap.sub_apply, Module.End.mul_apply] at this
      rw [momWord, map_add, vec_op, vec_single, one_smul, ih]
      have e (h) : word (whole T) ((p.1, h) :: l) = T.field p.1 h (word (whole T) l) := by simp [Sectors.word]
      have e' : word (whole T) (p :: l) = T.field p.1 p.2 (word (whole T) l) := by simp [Sectors.word]
      rw [e, e', ← this]
      exact add_sub_cancel _ _
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add X Y a b => simp only [map_add, a, b]
  | single l c => rw [mom, Finsupp.linearCombination_single, map_smul, w, vec_single, map_smul]

omit hE in
theorem vec_en (hF : Fields T) (k : ℕ) (X : Combo T) : vec (whole T) (en k X) = T.U.energy k (vec (whole T) X) := by
  induction k generalizing X with
  | zero => simp [en, PoincareRep.energy]
  | succ k ih =>
    have e : en (k + 1) X = en k ((1 + mom 0) X) := by simp only [en, pow_succ]; rfl
    have e' (w : T.U.smooth) : T.U.energy (k + 1) w = T.U.energy k ((1 + T.U.P 0) w) := by simp only [PoincareRep.energy, pow_succ]; rfl
    rw [e, e', ih, LinearMap.add_apply, map_add, vec_mom hF]
    rfl

omit hE in
theorem vec_turn (hr : Relativity T) (A : SL2) (X : Combo T) : (vec (whole T) (turnC A X) : T.H) = T.U.lor A (vec (whole T) X) := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add X Y a b => simp only [map_add, Submodule.coe_add, a, b]
  | single l c =>
    rw [turnC, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, vec_single, vec_single, Submodule.coe_smul, Submodule.coe_smul, map_smul]
    congr 1
    have := congrArg Subtype.val (lor_prod hr A l T.Ω)
    rw [show GoT.lo T A T.Ω = T.Ω from Subtype.ext (hr.vacuum_lor A)] at this
    exact this.symm

end

/-- Chain of the field bounds along a word: constants that depend on the labels only. -/
theorem word_bound {T : Theory} (hF : Fields T) : ∃ (K : List T.L → ℝ) (m : List T.L → Finset (ℕ × ℕ)), ∀ (l : List (T.L × Test)) (v : T.U.smooth), T.U.P 0 v = 0 →
    ‖((l.map fun p => T.field p.1 p.2).prod v : T.H)‖ ≤
      K (l.map Prod.fst) * (l.map fun p => (m (l.map Prod.fst)).sup (schwartzSeminormFamily ℂ E4 ℂ) p.2).prod * ‖(v : T.H)‖ := by
  classical
  have step (L : List T.L) : ∀ k, ∃ (K : ℝ) (m : Finset (ℕ × ℕ)), 0 ≤ K ∧ ∀ l : List (T.L × Test), l.map Prod.fst = L → ∀ v : T.U.smooth, T.U.P 0 v = 0 →
      ‖(T.U.energy k ((l.map fun p => T.field p.1 p.2).prod v) : T.H)‖ ≤
        K * (l.map fun p => m.sup (schwartzSeminormFamily ℂ E4 ℂ) p.2).prod * ‖(v : T.H)‖ := by
    induction L with
    | nil =>
      refine fun k => ⟨1, ∅, zero_le_one, fun l hl v hv => ?_⟩
      obtain rfl := List.map_eq_nil_iff.1 hl
      have : T.U.energy k v = v := by
        induction k with
        | zero => simp [PoincareRep.energy]
        | succ k ih => rw [PoincareRep.energy, pow_succ, Module.End.mul_apply, LinearMap.add_apply, hv, add_zero]; exact ih
      simp [this]
    | cons V L ih =>
      intro k
      obtain ⟨N, hN⟩ := hF.field_bound V
      obtain ⟨c, s, hc⟩ := hN k
      obtain ⟨K, m, K0, hm⟩ := ih (k + N)
      refine ⟨|c| * K, s ∪ m, by positivity, fun l hl v hv => ?_⟩
      obtain ⟨p, l, rfl⟩ : ∃ p l', l = p :: l' := by cases l with
        | nil => simp at hl
        | cons p l => exact ⟨p, l, rfl⟩
      simp only [List.map_cons, List.cons.injEq] at hl
      obtain ⟨rfl, hl⟩ := hl
      simp only [List.map_cons, List.prod_cons, Module.End.mul_apply]
      have a1 : s.sup (schwartzSeminormFamily ℂ E4 ℂ) p.2 ≤ (s ∪ m).sup (schwartzSeminormFamily ℂ E4 ℂ) p.2 := Seminorm.le_def.1 (Finset.sup_mono Finset.subset_union_left) _
      have a2 : (l.map fun p => m.sup (schwartzSeminormFamily ℂ E4 ℂ) p.2).prod ≤ (l.map fun p => (s ∪ m).sup (schwartzSeminormFamily ℂ E4 ℂ) p.2).prod :=
        List.prod_map_le_prod_map₀ _ _ (fun _ _ => apply_nonneg _ _) fun _ _ => Seminorm.le_def.1 (Finset.sup_mono Finset.subset_union_right) _
      have n1 : 0 ≤ s.sup (schwartzSeminormFamily ℂ E4 ℂ) p.2 := apply_nonneg _ _
      have n2 : 0 ≤ (l.map fun p => m.sup (schwartzSeminormFamily ℂ E4 ℂ) p.2).prod := List.prod_nonneg (by simp only [List.mem_map]; rintro _ ⟨_, _, rfl⟩; exact apply_nonneg _ _)
      calc _ ≤ c * s.sup (schwartzSeminormFamily ℂ E4 ℂ) p.2 * ‖(T.U.energy (k + N) ((l.map fun p => T.field p.1 p.2).prod v) : T.H)‖ := hc _ _
        _ ≤ |c| * (s ∪ m).sup (schwartzSeminormFamily ℂ E4 ℂ) p.2 *
            (K * (l.map fun p => (s ∪ m).sup (schwartzSeminormFamily ℂ E4 ℂ) p.2).prod * ‖(v : T.H)‖) := by
          gcongr
          · exact le_abs_self c
          · refine (hm l hl v hv).trans ?_
            gcongr
        _ = _ := by ring
  choose K m _ h using step
  refine ⟨fun L => K L 0, fun L => m L 0, fun l v hv => ?_⟩
  simpa [PoincareRep.energy] using h _ 0 l rfl v hv

theorem cellState_of (mb : MomentumBound) : CellState := by
  classical
  intro T hF hr C hC
  obtain ⟨K, m, wb⟩ := word_bound hF
  choose N c' s hb using hF.field_bound
  refine ⟨K, m, N, fun V k => |c' V k|, s, fun V k => abs_nonneg _, fun E hE h0 => ?_⟩
  haveI := C.prob
  have p : 0 < (C.μ E).toReal := ENNReal.toReal_pos h0 (measure_ne_top _ _)
  have p' : ((C.μ E).toReal : ℂ) ≠ 0 := by exact_mod_cast p.ne'
  have nΩ : ‖C.R E T.Ω‖ ^ 2 = (C.μ E).toReal := by
    have := C.vacuum E hE
    rw [R_inner C hE, inner_self_eq_norm_sq_to_K] at this
    exact Complex.ofReal_injective (by simpa using this)
  have wa (l' : List (T.L × Test)) (V h l) : word (whole T) (l' ++ (V, h) :: l) =
      (l'.map fun p => T.field p.1 p.2).prod (T.field V h (word (whole T) l)) := by simp [Sectors.word]
  have reg : Regular T K m (cell C E) := by
    constructor
    · intro l l' V V' h
      simp only [cell, wa, map_add, LinearMap.add_apply, Submodule.coe_add, inner_add_right, add_div]
    · intro l l' c V h
      simp only [cell, wa, map_smul, LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right, mul_div_assoc]
    · intro l l' V h h'
      simp only [cell, wa, map_add, LinearMap.add_apply, Submodule.coe_add, inner_add_right, add_div]
    · intro l l' V c h
      simp only [cell, wa, map_smul, LinearMap.smul_apply, Submodule.coe_smul, inner_smul_right, mul_div_assoc]
    · intro l
      rw [cell, norm_div, norm_real, Real.norm_of_nonneg p.le, div_le_iff₀ p, R_inner C hE]
      refine (norm_inner_le_norm _ _).trans ?_
      have q := wb l (C.res hE T.Ω) (by rw [← res_P C hE, momentum_vacuum hF]; exact Subtype.ext (map_zero (C.R E)))
      rw [← res_prod C hE] at q
      refine (mul_le_mul_of_nonneg_left q (norm_nonneg _)).trans (le_of_eq ?_)
      rw [← nΩ]
      change _ * (_ * ‖C.R E T.Ω‖) = _
      ring
  refine ⟨reg, ⟨⟨K, m, reg⟩, ?_, fun X Y => ?_, fun X => ?_, fun V h X Y => ?_, fun V μ h X Y => ?_, fun x X Y => ?_, fun A X Y => ?_, fun X => ?_, fun μ X => ?_, fun V k h X => ?_⟩⟩
  · have : word (whole T) [] = T.Ω := by simp [Sectors.word]
    rw [cell, this, C.vacuum E hE, div_self p']
  · rw [pair_cell C hE hF, pair_cell C hE hF, map_div₀, inner_conj_symm, conj_ofReal]
  · rw [sq_cell C hE hF]; positivity
  · rw [pair_cell C hE hF, pair_cell C hE hF, vec_op, vec_op]
    refine congrArg (· / _) ?_
    have a := hF.field_star V h (Deriv.cj h) (fun x => rfl) (C.res hE (vec (whole T) X)) (C.res hE (vec (whole T) Y))
    rw [C.field E hE V h (vec (whole T) X) _ rfl, C.field E hE (T.star V) (Deriv.cj h) (vec (whole T) Y) _ rfl] at a
    exact a
  · rw [pair_cell C hE hF, pair_cell C hE hF, vec_op, vec_op, ← mul_div_assoc, ← inner_smul_right, ← map_smul, ← Submodule.coe_smul,
      ← LinearMap.smul_apply]
    rw [← hF.field_der V μ h (∂_{EuclideanSpace.single μ (1 : ℝ)} h) (fun x => rfl)]
  · rw [pair_cell C hE hF, pair_cell C hE hF, vec_shift (F := whole T) hF, vec_shift (F := whole T) hF]
    refine congrArg (· / _) ?_
    exact (congrArg₂ (fun a b => ⟪a, b⟫_ℂ) (C.trans E hE x _) (C.trans E hE x _)).trans ((T.U.trans x).inner_map_map _ _)
  · rw [pair_cell C hE hF, pair_cell C hE hF, vec_turn hr, vec_turn hr, hC E hE, hC E hE, LinearIsometryEquiv.inner_map_map]
  · rw [sq_cell C hE hF, sq_cell C hE hF, vec_en hF, res_energy C hE]
    have := energy_mono hr.spectrum (Nat.zero_le 1) (C.res hE (vec (whole T) X))
    simp only [PoincareRep.energy, pow_zero, Module.End.one_apply] at this
    simp only [PoincareRep.energy]
    gcongr
  · rw [sq_cell C hE hF, sq_cell C hE hF, vec_en hF, vec_mom hF, res_energy C hE, res_P C hE]
    have := mb T.H T.U hr.spectrum μ (C.res hE (vec (whole T) X))
    gcongr
  · rw [sq_cell C hE hF, sq_cell C hE hF, vec_en hF, vec_en hF, vec_op, res_energy C hE, res_energy C hE, ← mul_div_assoc, ← mul_pow]
    have e : C.res hE ((whole T).field V h (vec (whole T) X)) = T.field V h (C.res hE (vec (whole T) X)) :=
      Subtype.ext (C.field E hE V h (vec (whole T) X) _ rfl).symm
    rw [e]
    have := hb V k h (C.res hE (vec (whole T) X))
    have q : 0 ≤ (s V k).sup (schwartzSeminormFamily ℂ E4 ℂ) h := apply_nonneg _ _
    gcongr
    refine this.trans ?_
    gcongr
    exact le_abs_self _

end Recon.Fib
