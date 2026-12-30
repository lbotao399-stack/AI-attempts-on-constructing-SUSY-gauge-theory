import Paper.Smooth
import Paper.Wilson

/-! # Integration by parts in the lattice theory -/
set_option linter.unusedSectionVars false
namespace Paper
open Matrix Complex MeasureTheory Module
open scoped Matrix.Norms.L2Operator ComplexOrder Topology
noncomputable section
variable {N : ℕ+} {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- `f` is a continuously differentiable function of the link matrices, tested with every linear functional. -/
def Smooth (f : GaugeField N → V) : Prop := ∀ φ : V →ₗ[ℂ] ℂ, ∃ Ψ : (Lattice N × Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) → ℂ,
  ContDiff ℝ 1 Ψ ∧ ∀ U, φ (f U)=Ψ fun e => (U e).val
/-- The derivative of `f` when the link `e` is multiplied by `exp (i t σ_a)` from the left. -/
def linkSlope [Module.Finite ℂ V] (e : Lattice N × Fin 4) (a : Fin 3) (f : GaugeField N → V) (U : GaugeField N) : V :=
  ∑ i, _root_.deriv (fun t => (finBasis ℂ V).coord i (f (turnLink e a t U))) 0 • finBasis ℂ V i
section
variable {f g : GaugeField N → V}
lemma smooth_const (v : V) : Smooth fun _ : GaugeField N => v := fun φ => ⟨fun _ => φ v,contDiff_const,fun _ => rfl⟩
lemma Smooth.map (h : Smooth f) (L : V →ₗ[ℂ] W) : Smooth fun U => L (f U) := fun φ => h (φ ∘ₗ L)
lemma Smooth.add (hf : Smooth f) (hg : Smooth g) : Smooth fun U => f U+g U := fun φ => by
  obtain ⟨A,a,ha⟩ := hf φ; obtain ⟨B,b,hb⟩ := hg φ
  exact ⟨_,a.add b,fun U => by rw [map_add,ha,hb]⟩
lemma Smooth.sum {ι : Type*} (s : Finset ι) {f : ι → GaugeField N → V} (h : ∀ i, Smooth (f i)) : Smooth fun U => ∑ i ∈ s, f i U := fun φ => by
  choose A a ha using fun i => h i φ
  exact ⟨_,ContDiff.sum fun i _ => a i,fun U => by simp only [map_sum,ha]; rfl⟩
lemma Smooth.scalar {c : GaugeField N → ℂ} (h : Smooth c) : ∃ Ψ : (Lattice N × Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) → ℂ,
    ContDiff ℝ 1 Ψ ∧ ∀ U, c U=Ψ fun e => (U e).val := h LinearMap.id
lemma smooth_scalar {c : GaugeField N → ℂ} {Ψ : (Lattice N × Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) → ℂ} (h : ContDiff ℝ 1 Ψ)
    (e : ∀ U, c U=Ψ fun e => (U e).val) : Smooth c := fun φ => ⟨fun M => φ 1*Ψ M,contDiff_const.mul h,fun U => by
  change φ (c U)=φ 1*Ψ _
  rw [← e]; conv_lhs => rw [← mul_one (c U),← smul_eq_mul,map_smul,smul_eq_mul,mul_comm]⟩
lemma Smooth.smul {c : GaugeField N → ℂ} (hc : Smooth c) (h : Smooth f) : Smooth fun U => c U • f U := fun φ => by
  obtain ⟨A,a,ha⟩ := hc.scalar; obtain ⟨B,b,hb⟩ := h φ
  exact ⟨_,a.mul b,fun U => by rw [map_smul,ha,hb,smul_eq_mul]⟩
lemma Smooth.mul {n : Type*} [Fintype n] [DecidableEq n] {f g : GaugeField N → Grass n} (hf : Smooth f) (hg : Smooth g) : Smooth fun U => f U*g U := by
  have e : (fun U => f U*g U)=fun U => ∑ i, (finBasis ℂ (Grass n)).coord i (f U) • LinearMap.mulLeft ℂ (finBasis ℂ (Grass n) i) (g U) := by
    funext U
    conv_lhs => rw [← (finBasis ℂ (Grass n)).sum_repr (f U),Finset.sum_mul]
    simp
  rw [e]
  exact Smooth.sum _ fun i => (hf.map _).smul (hg.map _)

/-- The derivative of the links along the path. -/
def linkPath (e : Lattice N × Fin 4) (a : Fin 3) (U : GaugeField N) : Lattice N × Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun e' => if e'=e then (I • pauli a)*(U e).val else 0
lemma link_path (e : Lattice N × Fin 4) (a : Fin 3) (U : GaugeField N) :
    HasDerivAt (fun t => fun e' => (turnLink e a t U e').val) (linkPath e a U) 0 := by
  refine hasDerivAt_pi.mpr fun e' => ?_
  unfold turnLink linkPath
  by_cases h : e'=e
  · subst h
    simp only [Function.update_self,if_true]
    refine (matrix_deriv fun i j => ?_ : HasDerivAt (fun t => (arc a t).val) (I • pauli a) 0).mul_const _
    simpa using arc_deriv a i j
  · simp only [Function.update_of_ne h,if_neg h]; exact hasDerivAt_const _ _
lemma linkPath_continuous (e : Lattice N × Fin 4) (a : Fin 3) : Continuous (linkPath e a) := by
  refine continuous_pi fun e' => ?_
  unfold linkPath
  split_ifs
  · exact continuous_const.mul (continuous_subtype_val.comp (continuous_apply e))
  · exact continuous_const
lemma links_val : Continuous fun U : GaugeField N => fun e => (U e).val := continuous_pi fun e => continuous_subtype_val.comp (continuous_apply e)
lemma Smooth.path (h : Smooth f) (e a) (φ : V →ₗ[ℂ] ℂ) : ∃ D : GaugeField N → ℂ, Continuous D ∧
    ∀ U, HasDerivAt (fun t => φ (f (turnLink e a t U))) (D U) 0 := by
  obtain ⟨Ψ,s,h⟩ := h φ
  refine ⟨fun U => fderiv ℝ Ψ (fun e => (U e).val) (linkPath e a U),
    ((s.continuous_fderiv one_ne_zero).comp links_val).clm_apply (linkPath_continuous e a),fun U => ?_⟩
  have d := (s.differentiable one_ne_zero (fun e => (U e).val)).hasFDerivAt
  simp only [h]
  have p := link_path e a U
  refine HasFDerivAt.comp_hasDerivAt (0:ℝ) ?_ p
  simpa only [turnLink_zero] using d
variable [Module.Finite ℂ V]
/-- The derivative exists. -/
lemma Smooth.slope (h : Smooth f) (e a) (U : GaugeField N) : Slope (fun t => f (turnLink e a t U)) (linkSlope e a f U) := fun φ => by
  have k : ∀ i, HasDerivAt (fun t => (finBasis ℂ V).coord i (f (turnLink e a t U))) (_root_.deriv (fun t => (finBasis ℂ V).coord i (f (turnLink e a t U))) 0) 0 :=
    fun i => by obtain ⟨D,_,d⟩ := h.path e a ((finBasis ℂ V).coord i); exact (d U).differentiableAt.hasDerivAt
  have q : (fun t => φ (f (turnLink e a t U)))=fun t => ∑ i, (finBasis ℂ V).coord i (f (turnLink e a t U))*φ (finBasis ℂ V i) := by
    funext t
    conv_lhs => rw [← (finBasis ℂ V).sum_repr (f (turnLink e a t U)),map_sum]
    simp
  rw [q,linkSlope,map_sum]
  simp only [map_smul,smul_eq_mul]
  exact HasDerivAt.fun_sum fun i _ => (k i).mul_const _
lemma continuous_tame {f : GaugeField N → V} (h : ∀ φ : V →ₗ[ℂ] ℂ, Continuous fun U => φ (f U)) : Tame f := fun φ =>
  ⟨(h φ).measurable,continuous_bounded (h φ)⟩
lemma Smooth.tame (h : Smooth f) : Tame f := continuous_tame fun φ => by
  obtain ⟨Ψ,s,e⟩ := h φ
  simp only [e]; exact s.continuous.comp links_val
lemma Smooth.slope_tame (h : Smooth f) (e a) : Tame (linkSlope e a f) := continuous_tame fun φ => by
  obtain ⟨D,c,d⟩ := h.path e a φ
  have : (fun U => φ (linkSlope e a f U))=D := funext fun U => (h.slope e a U φ).unique (d U)
  rw [this]; exact c
/-- The derivative is characterized by the slope. -/
lemma Smooth.slope_eq (h : Smooth f) {e a} {U : GaugeField N} {v : V} (k : Slope (fun t => f (turnLink e a t U)) v) : linkSlope e a f U=v := by
  refine (finBasis ℂ V).ext_elem fun i => ?_
  exact (h.slope e a U ((finBasis ℂ V).coord i)).unique (k ((finBasis ℂ V).coord i))
end

/-! ## One link -/
section
lemma site_odd (x y : Lattice N) (i : Fin 4) : fineSite y+unitStep i ≠ fineSite x := by
  intro h
  have k := congrFun h i
  simp only [fineSite,unitStep,Pi.add_apply,Pi.single_eq_same] at k
  have c := congrArg (ZMod.castHom (show 2 ∣ (N*2 : ℕ+).val from ⟨N.val,by simp [mul_comm]⟩) (ZMod 2)) k
  simp only [map_add,map_one,map_natCast] at c
  push_cast at c
  rw [show (2:ZMod 2)=0 from rfl,zero_mul,zero_mul] at c
  exact absurd c (by decide)
lemma site_injective : Function.Injective (fineSite (N:=N)) := by
  haveI : NeZero N.val := ⟨N.pos.ne'⟩
  intro x y h
  funext i
  have k := congrFun h i
  simp only [fineSite] at k
  have e := (ZMod.natCast_eq_natCast_iff' _ _ _).mp k
  have a := ZMod.val_lt (x i); have b := ZMod.val_lt (y i)
  have n : (N*2 : ℕ+).val=N.val*2 := by simp
  rw [n,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at e
  exact ZMod.val_injective _ (by omega)
/-- A turn of the first of the two gauge links turns the fermion link. -/
lemma links_turn (x : Lattice N) (i : Fin 4) (a t) (U : GaugeField (N*2)) :
    fermionLinks (turnLink (fineSite x,i) a t U)=turnLink (x,i) a t (fermionLinks U) := by
  funext ⟨y,j⟩
  have n : (fineSite y+unitStep j,j) ≠ (fineSite x,i) := fun h => site_odd x y j (congrArg Prod.fst h)
  by_cases h : (y,j)=(x,i)
  · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
    simp only [fermionLinks,turnLink,Function.update_self,Function.update_of_ne n,mul_assoc]
  · have m : (fineSite y,j) ≠ (fineSite x,i) := fun q => h (Prod.ext (site_injective (congrArg Prod.fst q)) (congrArg (fun z : Lattice (N*2) × Fin 4 => z.2) q))
    simp only [fermionLinks,turnLink,Function.update_of_ne n,Function.update_of_ne m,Function.update_of_ne h]
variable (cut : Lattice N) (w : Weight N)
/-- The matrix of the gluino action. -/
def pairForm (U : GaugeField (N*2)) : FieldOp N := onSpin chargeConj*overlap cut (fermionLinks U)
/-- Its derivative along the first gauge link of the fermion link `l`. -/
def pairSlope (l : Lattice N × Fin 4) (a : Fin 3) (U : GaugeField (N*2)) : FieldOp N := onSpin chargeConj*overlapSlope cut (fermionLinks U) l a
/-- The logarithmic derivative of the weight. -/
def logSlope (e : Lattice (N*2) × Fin 4) (a : Fin 3) (U : GaugeField (N*2)) : ℝ :=
  _root_.deriv (fun t => Real.log (w.density (turnLink e a t U))) 0
/-- A function that is masked outside the support of the weight. -/
def masked (M : GaugeField (N*2) → FieldOp N) (U : GaugeField (N*2)) : FieldOp N :=
  of fun p q => {U | Regular (fermionLinks U)}.indicator (fun U => M U p q) U
lemma masked_eq (M : GaugeField (N*2) → FieldOp N) {U} (h : Regular (fermionLinks U)) : masked M U=M U := by
  ext p q; exact Set.indicator_of_mem (s:={U | Regular (fermionLinks U)}) h (fun U => M U p q)
lemma masked_entry {M : GaugeField (N*2) → FieldOp N} (h : ContinuousOn M {U | Regular (fermionLinks U)}) (p q) :
    Measurable (fun U => masked M U p q) ∧ ∃ C, ∀ U, ‖masked M U p q‖ ≤ C :=
  mask_measurable (f:=fun U => M U p q) fun U k => (continuous_id.matrix_elem p q).continuousAt.comp_continuousWithinAt (h U k)
lemma tame_form {M : GaugeField (N*2) → FieldOp N} (h : ContinuousOn M {U | Regular (fermionLinks U)}) : Tame fun U => (form (masked M U) : Grassmann N) := by
  unfold form
  refine Tame.map (f:=fun U => ∑ p, ∑ q, masked M U p q • (gen p*gen q : Grassmann N))
    (Tame.sum _ fun p => Tame.sum _ fun q => (tame_const (gen p*gen q : Grassmann N)).smul (masked_entry h p q).1 (masked_entry h p q).2) ((1/2:ℂ) • LinearMap.id)
lemma form_continuous : ContinuousOn (pairForm cut) {U : GaugeField (N*2) | Regular (fermionLinks U)} :=
  continuousOn_const.mul ((overlap_continuous cut).comp links_continuous.continuousOn fun _ h => h)
lemma slope_continuous (l a) : ContinuousOn (pairSlope cut l a) {U : GaugeField (N*2) | Regular (fermionLinks U)} :=
  continuousOn_const.mul ((overlapSlope_continuous cut l a).comp links_continuous.continuousOn fun _ h => h)
variable {O : GaugeField (N*2) → Grassmann N}
/-- The integrand of the lattice integral. -/
def integrand (O : GaugeField (N*2) → Grassmann N) (U : GaugeField (N*2)) : ℂ := w.density U*berezinOn (gaussianOn (pairForm cut U)*O U)
lemma integrand_masked (U) : integrand cut w O U=w.density U*berezinOn (gaussianOn (masked (pairForm cut) U)*O U) := by
  unfold integrand
  by_cases h : w.density U=0
  · simp [h]
  · rw [masked_eq _ (w.regular U h)]
lemma tame_scalar {X : Type*} [MeasurableSpace X] {f : X → ℂ} (h : Tame f) : Measurable f ∧ ∃ C, ∀ x, ‖f x‖ ≤ C := h LinearMap.id
lemma integrand_tame (h : Tame O) : Tame (integrand cut w O) := by
  have e : integrand cut w O=fun U => (w.density U:ℂ) • berezinOn (gaussianOn (masked (pairForm cut) U)*O U) := funext (integrand_masked cut w)
  rw [e]
  have c := Complex.continuous_ofReal.comp w.continuous
  exact (((tame_gaussian (masked_entry (form_continuous cut))).mul h).map berezinOn).smul c.measurable (continuous_bounded c)
lemma integrand_integrable (h : Tame O) : Integrable (integrand cut w O) (gaugeMeasure (N*2)) := by
  obtain ⟨a,C,hC⟩ := tame_scalar (integrand_tame cut w h)
  exact Integrable.of_bound a.aestronglyMeasurable C (ae_of_all _ hC)
/-- What the derivative of the action contributes. -/
def linkForce (x : Lattice N) (i : Fin 4) (a : Fin 3) (U : GaugeField (N*2)) : Grassmann N :=
  (logSlope w (fineSite x,i) a U:ℂ) • 1+form (pairSlope cut (x,i) a U)
/-- **Integration by parts for one link.** -/
theorem link_identity (hw : Smooth fun U => (w.density U:ℂ)) (hO : Smooth O) (x : Lattice N) (i : Fin 4) (a : Fin 3) :
    Integrable (integrand cut w fun U => linkSlope (fineSite x,i) a O U+O U*linkForce cut w x i a U) (gaugeMeasure (N*2)) ∧
    ∫ U, integrand cut w (fun U => linkSlope (fineSite x,i) a O U+O U*linkForce cut w x i a U) U ∂gaugeMeasure (N*2)=0 := by
  set e := (fineSite x,i) with he
  obtain ⟨D,cD,dD⟩ := hw.path e a LinearMap.id
  simp only [LinearMap.id_apply] at dD
  have r : ∀ U, HasDerivAt (fun t => w.density (turnLink e a t U)) (D U).re 0 := fun U => reCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ) (dD U)
  have k : ∀ U, D U=((D U).re:ℂ) := fun U => (dD U).unique (r U).ofReal_comp
  -- the weight has slope zero where it vanishes
  have z : ∀ U, w.density U=0 → D U=0 := fun U h => by
    have m : IsLocalMin (fun t => w.density (turnLink e a t U)) 0 := Filter.Eventually.of_forall fun t => by
      simp only [turnLink_zero,h]; exact w.nonneg _
    rw [k U,m.hasDerivAt_eq_zero (r U),ofReal_zero]
  have l : ∀ U, (w.density U:ℂ)*logSlope w e a U=D U := fun U => by
    by_cases h : w.density U=0
    · rw [h,z U h]; simp
    have q := (r U).log (by simpa only [turnLink_zero] using h)
    simp only [turnLink_zero] at q
    unfold logSlope
    rw [q.deriv,k U,← ofReal_mul,mul_div_cancel₀ _ h,ofReal_re]
  set F := integrand cut w fun U => linkSlope e a O U+O U*linkForce cut w x i a U with hF
  -- the derivative of the integrand
  have d : ∀ U, HasDerivAt (fun t => integrand cut w O (turnLink e a t U)) (F U) 0 := fun U => by
    by_cases h : w.density U=0
    · have f0 : F U=0 := by rw [hF]; simp [integrand,h]
      obtain ⟨_,C,hC⟩ := tame_scalar (((tame_gaussian (masked_entry (form_continuous cut))).mul hO.tame).map berezinOn)
      have s := (r U)
      have e0 : (D U).re=0 := by rw [z U h,zero_re]
      rw [e0,hasDerivAt_iff_isLittleO] at s
      rw [f0,hasDerivAt_iff_isLittleO]
      simp only [turnLink_zero,h,sub_zero,smul_zero] at s ⊢
      have i0 : integrand cut w O U=0 := by simp [integrand,h]
      rw [i0]
      simp only [sub_zero]
      refine (Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun t => ?_)).trans_isLittleO s
      rw [integrand_masked,norm_mul,Complex.norm_real,mul_comm]
      exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
    have ev : ∀ᶠ t in 𝓝 (0:ℝ), Regular (turnLink (x,i) a t (fermionLinks U)) := by
      have c : ContinuousAt (fun t => w.density (turnLink e a t U)) 0 := (w.continuous.comp (turnLink_path e a U)).continuousAt
      have n := c.eventually_ne (y:=0) (by simpa only [turnLink_zero] using h)
      refine n.mono fun t ht => ?_
      rw [← links_turn]; exact w.regular _ ht
    have g := overlap_deriv cut (fermionLinks U) (x,i) a ev
    have g' : HasDerivAt (fun t => pairForm cut (turnLink e a t U)) (pairSlope cut (x,i) a U) 0 := by
      unfold pairForm pairSlope
      simp only [he,links_turn]
      exact g.const_mul _
    have s := (slope_gaussian (M:=fun t => pairForm cut (turnLink e a t U)) (M':=pairSlope cut (x,i) a U) fun p q => by
      exact ((Matrix.entryLinearMap ℝ ℂ p q).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt (0:ℝ) g')).mul (hO.slope e a U)
    have t := (dD U).mul (s berezinOn)
    refine t.congr_deriv ?_
    simp only [turnLink_zero,hF,integrand,linkForce]
    have c : ∀ y : Grassmann N, form (pairSlope cut (x,i) a U)*y=y*form (pairSlope cut (x,i) a U) := fun y =>
      (Subalgebra.mem_center_iff.mp (form_even _) y).symm
    rw [mul_assoc (gaussianOn _) (form _),c,mul_add,mul_add,mul_smul_comm,mul_one,mul_add,mul_smul_comm,map_add,map_add,map_add,map_smul,smul_eq_mul,← l U]
    ring
  have tF : Tame F := by
    have g := tame_gaussian (masked_entry (form_continuous cut))
    have c := Complex.continuous_ofReal.comp w.continuous
    have t := ((((g.mul (hO.slope_tame e a)).map berezinOn).smul c.measurable (continuous_bounded c)).add
      (((g.mul hO.tame).map berezinOn).smul cD.measurable (continuous_bounded cD))).add
      (((g.mul (hO.tame.mul (tame_form (slope_continuous cut (x,i) a)))).map berezinOn).smul c.measurable (continuous_bounded c))
    refine Eq.subst (motive:=fun f : GaugeField (N*2) → ℂ => Tame f) (funext fun U => ?_) t
    rw [hF,integrand_masked]
    by_cases h : w.density U=0
    · simp [h,z U h]
    · rw [masked_eq _ (w.regular U h),masked_eq _ (w.regular U h),← l U]
      unfold linkForce
      simp only [mul_add,mul_smul_comm,mul_one,map_add,map_smul,smul_eq_mul,Function.comp_apply]
      ring
  obtain ⟨mF,bF⟩ := tame_scalar tF
  obtain ⟨mO,bO⟩ := tame_scalar (integrand_tame cut w hO.tame)
  refine ⟨?_,integral_slope e a mO bO mF bF d⟩
  obtain ⟨C,hC⟩ := bF
  exact Integrable.of_bound mF.aestronglyMeasurable C (ae_of_all _ hC)
end
end
end Paper
