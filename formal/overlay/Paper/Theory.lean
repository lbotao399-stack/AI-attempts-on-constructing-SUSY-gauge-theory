import Paper.Transport
import Paper.Tame
import Paper.Identities

/-! # Lattice theories and their block averages

A theory consists of a finite measure on gauge fields and, for each gauge field, a linear functional on the Grassmann
algebra of the gluino. One block step integrates out all fields that have the same averages. -/
namespace Paper
open Matrix Complex MeasureTheory Module
noncomputable section
variable {N : ℕ+}

/-- A lattice theory on the gluino lattice of period `N`. -/
structure Theory (N : ℕ+) where
  measure : Measure (GaugeField (N*2))
  finite : IsFiniteMeasure measure
  /-- The integral over the gluino at a fixed gauge field. -/
  gluino : GaugeField (N*2) → Grassmann N →ₗ[ℂ] ℂ
  integrable : ∀ A, Integrable (fun U => gluino U A) measure
/-- The integral of an observable. -/
def Theory.value (T : Theory N) (O : GaugeField (N*2) → Grassmann N) : ℂ := ∫ U, T.gluino U (O U) ∂T.measure

lemma Theory.integrable_tame (T : Theory N) {O : GaugeField (N*2) → Grassmann N} (h : Tame O) :
    Integrable (fun U => T.gluino U (O U)) T.measure := by
  have e : (fun U => T.gluino U (O U)) = fun U => ∑ i, (finBasis ℂ (Grassmann N)).coord i (O U) • T.gluino U (finBasis ℂ _ i) := by
    funext U; exact Tame.expand (X:=GaugeField (N*2)) O (T.gluino U) U
  rw [e]
  refine integrable_finsetSum _ fun i _ => ?_
  obtain ⟨a,C,hC⟩ := h ((finBasis ℂ (Grassmann N)).coord i)
  exact (T.integrable _).bdd_mul a.aestronglyMeasurable (ae_of_all _ hC)

section Measurability
lemma transport_continuous (w : List Step) : ∀ x : Lattice N, Continuous fun U : GaugeField N => transport U x w := by
  induction w with
  | nil => intro x; exact continuous_const
  | cons s w ih =>
    intro x
    unfold transport
    split_ifs
    · exact (continuous_apply _).mul (ih _)
    · exact (continuous_apply (A:=fun _ => SU2) (x-unitStep s.1,s.1)).inv.mul (ih _)
lemma measurable_su {X : Type*} [MeasurableSpace X] {f : X → SU2} (h : ∀ i j, Measurable fun x => (f x).val i j) : Measurable f := by
  have c : Continuous fun g : SU2 => (fun i j => g.val i j : Fin 2 → Fin 2 → ℂ) :=
    continuous_pi fun i => continuous_pi fun j => continuous_subtype_val.matrix_elem i j
  have e := (c.isClosedEmbedding fun g h k => Subtype.ext (funext fun i => funext fun j => congrFun (congrFun k i) j)).measurableEmbedding
  exact e.measurable_comp_iff.mp (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => h i j)
lemma crossing_measurable (y : Lattice (N*2)) (i a b) : Measurable fun U : GaugeField (N*3*2) => crossingSum U y i a b := by
  unfold crossingSum
  simp only [Matrix.sum_apply]
  exact (continuous_finsetSum _ fun d _ => (continuous_subtype_val.comp (transport_continuous _ _)).matrix_elem a b).measurable
lemma block_formula (U : GaugeField (N*3*2)) (y : Lattice (N*2)) (i a b) : (blockGauge U (y,i)).val a b =
    if crossingSum U y i 0 0 = 0 ∧ crossingSum U y i 0 1 = 0 then (transport U (centerSite y) (List.replicate 3 (i,true))).val a b
    else ((√(normSq (crossingSum U y i 0 0)+normSq (crossingSum U y i 0 1)) : ℝ) : ℂ)⁻¹ * crossingSum U y i a b := by
  classical
  by_cases h : ∃ g : SU2, ∃ r : ℝ, 0 < r ∧ crossingSum U y i = (r:ℂ) • g.val
  · have e : blockGauge U (y,i) = h.choose := dif_pos h
    obtain ⟨r,hr,q⟩ := h.choose_spec
    rw [e]
    set g := h.choose
    have n : normSq (g.val 0 0)+normSq (g.val 0 1) = 1 := by
      have d := (mem_specialUnitaryGroup_iff.mp g.property).2
      have k := quaternion_su g
      rw [det_fin_two,k.1,k.2,Complex.star_def,mul_neg,sub_neg_eq_add,Complex.mul_conj,Complex.mul_conj] at d
      exact_mod_cast d
    have s : normSq (crossingSum U y i 0 0)+normSq (crossingSum U y i 0 1) = r^2 := by
      rw [q]; simp only [Matrix.smul_apply,smul_eq_mul,map_mul,normSq_ofReal]
      linear_combination r^2*n
    rw [if_neg]
    · rw [s,Real.sqrt_sq hr.le,q,Matrix.smul_apply,smul_eq_mul,← mul_assoc,inv_mul_cancel₀ (ofReal_ne_zero.mpr hr.ne'),one_mul]
    · rintro ⟨z,w⟩
      rw [z,w] at s; simp at s; exact hr.ne' (pow_eq_zero_iff two_ne_zero |>.mp s.symm)
  · have e : blockGauge U (y,i) = transport U (centerSite y) (List.replicate 3 (i,true)) := dif_neg h
    have z : crossingSum U y i = 0 := by by_contra k; exact h (block_exists U y i k)
    rw [e,if_pos ⟨by rw [z]; rfl,by rw [z]; rfl⟩]
theorem blockGauge_measurable : Measurable (blockGauge (N:=N)) := by
  refine measurable_pi_lambda _ fun ⟨y,i⟩ => measurable_su fun a b => ?_
  simp only [block_formula]
  have m := crossing_measurable (N:=N) y i
  refine Measurable.ite ?_ ?_ ?_
  · exact (m 0 0 (measurableSet_singleton 0)).inter (m 0 1 (measurableSet_singleton 0))
  · exact ((continuous_subtype_val.comp (transport_continuous _ _)).matrix_elem a b).measurable
  · refine Measurable.mul (Measurable.inv (measurable_ofReal.comp ?_)) (m a b)
    exact (((continuous_normSq.measurable.comp (m 0 0)).add (continuous_normSq.measurable.comp (m 0 1)))).sqrt
lemma blockGluino_continuous (p : Component N) (q) : Continuous fun U : GaugeField (N*3*2) => blockGluino U p q := by
  unfold blockGluino cellTransport
  simp only [of_apply,Matrix.sum_apply]
  refine continuous_const.mul (continuous_finsetSum _ fun d _ => ?_)
  split_ifs
  · exact (Continuous.const_smul (adjoint_continuous.comp (transport_continuous _ _)) (1/9:ℂ)).matrix_elem _ _
  · exact continuous_const
lemma continuous_bounded {X : Type*} [TopologicalSpace X] [CompactSpace X] {f : X → ℂ} (h : Continuous f) : ∃ C, ∀ x, ‖f x‖ ≤ C := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn h.continuousOn
  exact ⟨C,fun x => hC x trivial⟩
end Measurability

/-- An observable of the block fields, as an observable of the fine fields. -/
def blockObservable (O : GaugeField (N*2) → Grassmann N) (U : GaugeField (N*3*2)) : Grassmann (N*3) :=
  subst (blockGluino U) (O (blockGauge U))
lemma tame_blockGluino (A : Grassmann N) : Tame fun U : GaugeField (N*3*2) => subst (blockGluino U) A :=
  tame_subst (fun p q => (blockGluino_continuous p q).measurable) (fun p q => continuous_bounded (blockGluino_continuous p q)) A
lemma tame_block {O : GaugeField (N*2) → Grassmann N} (h : Tame O) : Tame (blockObservable O) := by
  have : Tame fun U : GaugeField (N*3*2) => O (blockGauge U) := fun φ =>
    ⟨(h φ).1.comp blockGauge_measurable,(h φ).2.imp fun C k x => k _⟩
  exact this.apply (L:=fun U => (subst (blockGluino U)).toLinearMap) tame_blockGluino

/-- The integral of the fine fields with given averages exists. -/
theorem block_step (T : Theory (N*3)) : ∃ S : Theory N, S.measure = T.measure.map blockGauge ∧
    ∀ O, Tame O → S.value O = T.value (blockObservable O) := by
  haveI := T.finite
  have H := fun i => push_down (μ:=T.measure) blockGauge_measurable
    (fun U => T.gluino U (subst (blockGluino U) (finBasis ℂ (Grassmann N) i))) (T.integrable_tame (tame_blockGluino _))
  choose h mh ih eh using H
  refine ⟨⟨T.measure.map blockGauge,inferInstance,fun V => (finBasis ℂ (Grassmann N)).constr ℂ fun i => h i V,fun A => ?_⟩,rfl,fun O hO => ?_⟩
  · simp only [Basis.constr_apply_fintype]
    exact integrable_finsetSum _ fun i _ => (ih i).smul ((finBasis ℂ (Grassmann N)).equivFun A i)
  · unfold Theory.value
    dsimp only
    have l : ∀ V, ((finBasis ℂ (Grassmann N)).constr ℂ fun i => h i V) (O V) = ∑ i, h i V * (finBasis ℂ (Grassmann N)).coord i (O V) := by
      intro V
      rw [Basis.constr_apply_fintype]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    have r : ∀ U, T.gluino U (blockObservable O U) = ∑ i, T.gluino U (subst (blockGluino U) (finBasis ℂ (Grassmann N) i)) *
        (finBasis ℂ (Grassmann N)).coord i (O (blockGauge U)) := by
      intro U
      have := Tame.expand (X:=GaugeField (N*2)) O (T.gluino U ∘ₗ (subst (blockGluino U)).toLinearMap) (blockGauge U)
      refine Eq.trans this (Finset.sum_congr rfl fun i _ => mul_comm _ _)
    simp only [l,r]
    have b := fun i => hO ((finBasis ℂ (Grassmann N)).coord i)
    rw [integral_finsetSum,integral_finsetSum]
    · exact Finset.sum_congr rfl fun i _ => eh i _ (b i).1 (b i).2
    · intro i _
      exact (T.integrable_tame (tame_blockGluino _)).mul_bdd (c:=(b i).2.choose) ((b i).1.comp blockGauge_measurable).aestronglyMeasurable
        (ae_of_all _ fun U => (b i).2.choose_spec _)
    · intro i _
      exact (ih i).mul_bdd (c:=(b i).2.choose) (b i).1.aestronglyMeasurable (ae_of_all _ fun U => (b i).2.choose_spec _)
/-- **One block step.** -/
def Theory.block (T : Theory (N*3)) : Theory N := (block_step T).choose
theorem block_value (T : Theory (N*3)) {O} (h : Tame O) : T.block.value O = T.value (blockObservable O) :=
  (block_step T).choose_spec.2 O h
theorem block_measure (T : Theory (N*3)) : T.block.measure = T.measure.map blockGauge := (block_step T).choose_spec.1

/-! ## Gauge invariance -/
/-- The gauge transformation of an observable. -/
def turned (t : Lattice (N*2) → SU2) (O : GaugeField (N*2) → Grassmann N) (U : GaugeField (N*2)) : Grassmann N :=
  subst (rotate (t ∘ fineSite)) (O (gaugeTransform t U))
def Theory.Invariant (T : Theory N) : Prop := ∀ t O, Tame O → T.value (turned t O) = T.value O
lemma transform_continuous (t : Lattice N → SU2) : Continuous (gaugeTransform t) := by unfold gaugeTransform; fun_prop
lemma tame_turned (t : Lattice (N*2) → SU2) {O : GaugeField (N*2) → Grassmann N} (h : Tame O) : Tame (turned t O) := by
  have : Tame fun U => O (gaugeTransform t U) := fun φ =>
    ⟨(h φ).1.comp (transform_continuous t).measurable,(h φ).2.imp fun C k x => k _⟩
  exact this.map (subst (rotate (t ∘ fineSite))).toLinearMap
lemma centerSite_injective : Function.Injective (centerSite (N:=N)) := by
  intro x y h
  funext i
  have k := congrFun h i
  haveI : NeZero ((N*2 : ℕ+).val) := ⟨(N*2).ne_zero⟩
  have m : (N*3*2 : ℕ+).val=3*(N*2 : ℕ+).val := by simp only [PNat.val_ofNat,PNat.mul_coe]; ring
  have a := (x i).val_lt; have b := (y i).val_lt
  simp only [centerSite] at k
  rw [ZMod.natCast_eq_natCast_iff'] at k
  rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at k
  exact ZMod.val_injective _ (by omega)
theorem block_invariant (T : Theory (N*3)) (h : T.Invariant) : T.block.Invariant := by
  intro t O hO
  obtain ⟨t',ht⟩ : ∃ t' : Lattice (N*3*2) → SU2, t' ∘ centerSite = t :=
    ⟨Function.extend centerSite t 1,funext fun x => centerSite_injective.extend_apply _ _ _⟩
  rw [block_value T (tame_turned t hO),block_value T hO,← h t' _ (tame_block hO)]
  congr 1; funext U
  change subst (blockGluino U) (subst (rotate (t ∘ fineSite)) (O (gaugeTransform t (blockGauge U)))) =
    subst (rotate (t' ∘ fineSite)) (subst (blockGluino (gaugeTransform t' U)) (O (blockGauge (gaugeTransform t' U))))
  have c := blockGluino_covariant t' U
  rw [← Function.comp_assoc,ht] at c
  rw [blockGauge_covariant,ht,subst_comp,subst_comp,c]

/-! ## Several steps -/
/-- The period after `k` refinements. -/
def fine (N : ℕ+) : ℕ → ℕ+
  | 0 => N
  | k+1 => fine N k*3
/-- `k` block steps. -/
def Theory.blocks : (k : ℕ) → Theory (fine N k) → Theory N
  | 0,T => T
  | k+1,T => Theory.blocks k (Theory.block T)
/-- An observable of the block fields after `k` steps, as an observable of the original fields. -/
def pull (O : GaugeField (N*2) → Grassmann N) : (k : ℕ) → GaugeField (fine N k*2) → Grassmann (fine N k)
  | 0 => O
  | k+1 => blockObservable (pull O k)
lemma tame_pull {O : GaugeField (N*2) → Grassmann N} (h : Tame O) : ∀ k, Tame (pull O k)
  | 0 => h
  | k+1 => tame_block (tame_pull h k)
theorem blocks_value {O : GaugeField (N*2) → Grassmann N} (h : Tame O) : ∀ k (T : Theory (fine N k)),
    (T.blocks k).value O = T.value (pull O k)
  | 0,_ => rfl
  | k+1,T => (blocks_value h k T.block).trans (block_value T (tame_pull h k))
theorem blocks_invariant : ∀ k (T : Theory (fine N k)), T.Invariant → (T.blocks k).Invariant
  | 0,_,h => h
  | k+1,T,h => blocks_invariant k T.block (block_invariant T h)

/-! ## The original lattice theory -/
section Original
variable (cut : Lattice N)
lemma mask_measurable {f : GaugeField (N*2) → ℂ} (h : ContinuousOn f {U | Regular (fermionLinks U)}) :
    Measurable ({U | Regular (fermionLinks U)}.indicator f) ∧ ∃ C, ∀ U, ‖{U | Regular (fermionLinks U)}.indicator f U‖ ≤ C := by
  classical
  have c : IsClosed {U : GaugeField (N*2) | Regular (fermionLinks U)} := regular_closed.preimage links_continuous
  constructor
  · rw [← Set.piecewise_eq_indicator]
    exact h.measurable_piecewise continuousOn_const c.measurableSet
  · obtain ⟨C,hC⟩ := c.isCompact.exists_bound_of_continuousOn h
    refine ⟨max C 0,fun U => ?_⟩
    by_cases k : U ∈ {U | Regular (fermionLinks U)}
    · rw [Set.indicator_of_mem k]; exact (hC U k).trans (le_max_left _ _)
    · rw [Set.indicator_of_notMem k,norm_zero]; exact le_max_right _ _
lemma tame_gaussian {n X : Type*} [Fintype n] [DecidableEq n] [MeasurableSpace X] {M : X → Matrix n n ℂ}
    (h : ∀ p q, Measurable (fun x => M x p q) ∧ ∃ C, ∀ x, ‖M x p q‖ ≤ C) : Tame fun x => gaussianOn (M x) := by
  have f : Tame fun x => form (M x) := by
    unfold form
    have : Tame fun x => ∑ p, ∑ q, M x p q • (gen p*gen q : Grass n) :=
      Tame.sum _ fun p => Tame.sum _ fun q => Tame.smul (h p q).1 (h p q).2 (tame_const _)
    exact this.map ((1/2:ℂ) • LinearMap.id)
  have g : ∀ k : ℕ, Tame fun x => form (M x)^k := by
    intro k
    induction k with
    | zero => simpa only [pow_zero] using tame_const (X:=X) (1 : Grass n)
    | succ k ih => simpa only [pow_succ] using ih.mul f
  unfold gaussianOn
  exact Tame.sum _ fun k => (g k).map ((k.factorial:ℂ)⁻¹ • LinearMap.id)
lemma kernel_continuous (p q) : ContinuousOn (fun U : GaugeField (N*2) => kernel cut (fermionLinks U) p q) {U | Regular (fermionLinks U)} := by
  have o : ContinuousOn (fun U : GaugeField (N*2) => onSpin chargeConj * (overlap cut (fermionLinks U) - 1)) {U | Regular (fermionLinks U)} :=
    continuousOn_const.mul (((overlap_continuous cut).comp links_continuous.continuousOn fun _ h => h).sub continuousOn_const)
  unfold kernel
  rcases p with p | p <;> rcases q with q | q
  · exact continuousOn_const
  · exact continuousOn_const
  · exact continuousOn_const
  · exact fun U h => ((continuous_id.matrix_elem p q).continuousAt.comp_continuousWithinAt (o U h))
/-- The theory with weight `w`, the overlap operator, and a Gaussian average of the gluino at each site. -/
def original (w : Weight N) : Theory N where
  measure := gaugeMeasure (N*2)
  finite := inferInstance
  gluino U := (w.density U : ℂ) • fiber cut (fermionLinks U)
  integrable A := by
    classical
    let M : GaugeField (N*2) → Matrix (Component N ⊕ Component N) (Component N ⊕ Component N) ℂ := fun U => of fun p q =>
      {U | Regular (fermionLinks U)}.indicator (fun U => kernel cut (fermionLinks U) p q) U
    have g : Tame fun U => gaussianOn (M U) := tame_gaussian fun p q => mask_measurable (kernel_continuous cut p q)
    have d : ∃ C, ∀ U, ‖(w.density U:ℂ)‖ ≤ C := continuous_bounded (continuous_ofReal.comp w.continuous)
    obtain ⟨a,C,hC⟩ := (g.smul (measurable_ofReal.comp w.continuous.measurable) d) (berezinOn ∘ₗ LinearMap.mulRight ℂ (subst first A))
    refine (Integrable.of_bound a.aestronglyMeasurable C (ae_of_all _ hC)).congr (ae_of_all _ fun U => ?_)
    by_cases h : w.density U = 0
    · simp [h]
    have e : M U = kernel cut (fermionLinks U) := by
      ext p q
      exact Set.indicator_of_mem (s:={U | Regular (fermionLinks U)}) (w.regular U h) (fun U => kernel cut (fermionLinks U) p q)
    simp only [Function.comp_apply,e,map_smul,LinearMap.smul_apply]
    rfl
lemma first_change {n : Type*} [Fintype n] [DecidableEq n] {K K' : Matrix (n ⊕ n) (n ⊕ n) ℂ} {R : Matrix n n ℂ}
    (k : (fromBlocks R 0 0 R)ᵀ * K' * fromBlocks R 0 0 R = K) (d : det (fromBlocks R 0 0 R) = 1) (A : Grass n) :
    berezinOn (gaussianOn K * subst first (subst R A)) = berezinOn (gaussianOn K' * subst first A) := by
  have e := berezin_subst (fromBlocks R 0 0 R) (gaussianOn K'*subst first A)
  rw [d,one_mul,map_mul,gaussian_subst,k] at e
  have q : subst (fromBlocks R 0 0 R) (subst first A) = subst first (subst R A) :=
    (subst_comp _ _ A).trans ((congrArg (fun S => subst S A) (first_mul R 0 R)).symm.trans (subst_comp _ _ A).symm)
  rwa [q] at e
lemma fiber_gauge (t : Lattice N → SU2) (U : GaugeField N) (h : Regular U) (A : Grassmann N) :
    fiber cut U (subst (rotate t) A) = fiber cut (gaugeTransform t U) A := by
  set R := rotate t with hR
  have o : Rᵀ*R = 1 := by rw [hR,rotate_transpose]; exact (rotate_mem t).1
  have b : ∀ S : Matrix (Fin 4) (Fin 4) ℂ, Rᵀ*(onSpin S*R) = onSpin S := fun S => by
    rw [hR,rotate_spin,← mul_assoc,← hR,o,one_mul]
  have g := overlap_gauge cut U t h
  have k : (fromBlocks R 0 0 R)ᵀ * kernel cut (gaugeTransform t U) * fromBlocks R 0 0 R = kernel cut U := by
    unfold kernel
    rw [fromBlocks_transpose,fromBlocks_multiply,fromBlocks_multiply]
    simp only [transpose_zero,zero_mul,mul_zero,add_zero,zero_add]
    have c := b chargeConj
    have d : Rᵀ*(onSpin chargeConj*(overlap cut (gaugeTransform t U)-1))*R = onSpin chargeConj*(overlap cut U-1) := by
      calc _ = Rᵀ*(onSpin chargeConj*(overlap cut (gaugeTransform t U)*R-R)) := by noncomm_ring
        _ = (Rᵀ*(onSpin chargeConj*R))*(overlap cut U-1) := by rw [g]; noncomm_ring
        _ = _ := by rw [c]
    rw [d,mul_neg,neg_mul,mul_assoc,c]
  have dt : det (fromBlocks R 0 0 R) = 1 := by
    rw [det_fromBlocks_zero₂₁,← det_transpose R,rotate_det,one_mul]
  exact first_change k dt A
theorem original_invariant (w : Weight N) : (original cut w).Invariant := by
  intro t O _
  unfold Theory.value original
  dsimp only
  refine Eq.trans ?_ ((gauge_preserves t).integral_comp (gauge_embedding t) _)
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  dsimp only
  rw [w.invariant]
  by_cases h : w.density U = 0
  · simp [h]
  · simp only [LinearMap.smul_apply]
    unfold turned
    rw [fiber_gauge cut _ _ (w.regular U h),links_gauge]
end Original
end
end Paper
