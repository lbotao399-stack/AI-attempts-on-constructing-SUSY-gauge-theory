import Paper.Variation
import Paper.Identities
import Paper.Step03
import Paper.Step24

/-! # Integration at fixed fermion links

Fixing a fermion link prescribes the first fine link once the second has
been chosen. The unused fine links retain their original Haar measures.
All identities below include the wrap around the period.
-/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory
variable {N : ℕ+}

/-- Place the multiplier on the first fine link of each product. -/
def liftLinks (W : GaugeField N) : GaugeField (N*2) :=
  fun e => Function.extend fineSite (fun x => W (x,e.2)) (fun _ => 1) e.1

lemma first (W : GaugeField N) (x : Lattice N) (i : Fin 4) :
    liftLinks W (fineSite x,i) = W (x,i) :=
  site_injective.extend_apply (fun y => W (y,i)) (fun _ => 1) x

lemma outside (W : GaugeField N) (y : Lattice (N*2)) (i : Fin 4)
    (hy : ¬∃ x : Lattice N, fineSite x = y) : liftLinks W (y,i) = 1 :=
  Function.extend_apply' (fun x => W (x,i)) (fun _ => 1) y hy

lemma second (W : GaugeField N) (x : Lattice N) (i : Fin 4) :
    liftLinks W (fineSite x+unitStep i,i) = 1 :=
  outside W _ _ fun ⟨y,h⟩ => site_odd y x i h.symm

lemma continuous_lift : Continuous (liftLinks (N:=N)) := by
  refine continuous_pi fun ⟨y,i⟩ => ?_
  by_cases h : ∃ x : Lattice N, fineSite x = y
  · obtain ⟨x,rfl⟩ := h
    simp only [first]
    exact continuous_apply _
  · simp only [outside _ y i h]
    exact continuous_const

lemma links_mul (W : GaugeField N) (U : GaugeField (N*2)) :
    fermionLinks (liftLinks W * U) = W * fermionLinks U := by
  funext ⟨x,i⟩
  simp only [fermionLinks,Pi.mul_apply,first,second,one_mul,mul_assoc]

/-- Keep every fine link except the first link in each fermion link.
Set the ordered two-link products to `V`. -/
def fill (V : GaugeField N) (U : GaugeField (N*2)) : GaugeField (N*2) :=
  liftLinks (V * (fermionLinks U)⁻¹) * U

lemma continuous_fill :
    Continuous fun p : GaugeField N × GaugeField (N*2) => fill p.1 p.2 :=
  (continuous_lift.comp (continuous_fst.mul (links_continuous.comp continuous_snd).inv)).mul
    continuous_snd

lemma links_fill (V : GaugeField N) (U : GaugeField (N*2)) :
    fermionLinks (fill V U) = V := by
  rw [fill,links_mul,inv_mul_cancel_right]

lemma fill_first (V : GaugeField N) (U : GaugeField (N*2)) (x : Lattice N) (i : Fin 4) :
    fill V U (fineSite x,i) = V (x,i) * (U (fineSite x+unitStep i,i))⁻¹ := by
  simp only [fill,Pi.mul_apply,first,Pi.inv_apply,fermionLinks,mul_inv_rev]
  group

lemma fill_outside (V : GaugeField N) (U : GaugeField (N*2)) (y : Lattice (N*2)) (i : Fin 4)
    (hy : ¬∃ x : Lattice N, fineSite x = y) : fill V U (y,i) = U (y,i) := by
  rw [fill,Pi.mul_apply,outside _ _ _ hy,one_mul]

lemma fill_links (U : GaugeField (N*2)) : fill (fermionLinks U) U = U := by
  funext ⟨y,i⟩
  by_cases h : ∃ x : Lattice N, fineSite x = y
  · obtain ⟨x,rfl⟩ := h
    rw [fill_first,fermionLinks]
    exact mul_inv_cancel_right _ _
  · exact fill_outside _ _ y i h

lemma fill_fill (V W : GaugeField N) (U : GaugeField (N*2)) :
    fill V (fill W U) = fill V U := by
  funext ⟨y,i⟩
  by_cases h : ∃ x : Lattice N, fineSite x = y
  · obtain ⟨x,rfl⟩ := h
    rw [fill_first,fill_first,fill_outside W _ _ _ (fun ⟨z,hz⟩ => site_odd z x i hz.symm)]
  · rw [fill_outside _ _ _ _ h,fill_outside _ _ _ _ h,fill_outside _ _ _ _ h]

lemma fill_gauge (t : Lattice (N*2) → SU2) (V : GaugeField N) (U : GaugeField (N*2)) :
    fill (gaugeTransform (t ∘ fineSite) V) (gaugeTransform t U) =
      gaugeTransform t (fill V U) := by
  funext ⟨y,i⟩
  by_cases h : ∃ x : Lattice N, fineSite x = y
  · obtain ⟨x,rfl⟩ := h
    simp only [fill_first,gaugeTransform,Function.comp_apply,site_twice]
    group
  · simp only [fill_outside _ _ y i h,gaugeTransform]

end Paper.FermionFiber
end

/-! ## The joint Haar law of a fermion link field and the remaining fine links -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory
variable {N : ℕ+}

lemma right_shift (W : GaugeField N) :
    MeasurePreserving (fun V => V * W) (gaugeMeasure N) (gaugeMeasure N) := by
  unfold gaugeMeasure
  exact measurePreserving_pi (fun _ : Lattice N × Fin 4 => haar) (fun _ => haar)
    (f:=fun e u => u * W e) fun e => haar_right (W e)

lemma left_shift (W : GaugeField N) :
    MeasurePreserving (fun V => W * V) (gaugeMeasure N) (gaugeMeasure N) := by
  unfold gaugeMeasure
  exact measurePreserving_pi (fun _ : Lattice N × Fin 4 => haar) (fun _ => haar)
    (f:=fun e u => W e * u) fun e => measurePreserving_mul_left haar (W e)

/-- Conditional on the fine field, replacing an independent coarse
field by the multiplier of its first links preserves product Haar. -/
lemma multiplier_preserves :
    MeasurePreserving
      (fun p : GaugeField N × GaugeField (N*2) => (p.1 * (fermionLinks p.2)⁻¹,p.2))
      ((gaugeMeasure N).prod (gaugeMeasure (N*2)))
      ((gaugeMeasure N).prod (gaugeMeasure (N*2))) := by
  have s : MeasurePreserving
      (fun p : GaugeField (N*2) × GaugeField N => (p.1,p.2 * (fermionLinks p.1)⁻¹))
      ((gaugeMeasure (N*2)).prod (gaugeMeasure N))
      ((gaugeMeasure (N*2)).prod (gaugeMeasure N)) :=
    (MeasurePreserving.id _).skew_product (g:=fun U V => V * (fermionLinks U)⁻¹)
      (continuous_snd.mul (links_continuous.comp continuous_fst).inv).measurable
      (ae_of_all _ fun U => (right_shift (fermionLinks U)⁻¹).map_eq)
  exact Measure.measurePreserving_swap.comp (s.comp Measure.measurePreserving_swap)

lemma apply_preserves :
    MeasurePreserving
      (fun p : GaugeField N × GaugeField (N*2) => (p.1,liftLinks p.1 * p.2))
      ((gaugeMeasure N).prod (gaugeMeasure (N*2)))
      ((gaugeMeasure N).prod (gaugeMeasure (N*2))) :=
  (MeasurePreserving.id _).skew_product (g:=fun W U => liftLinks W * U)
    ((continuous_lift.comp continuous_fst).mul continuous_snd).measurable
    (ae_of_all _ fun W => (left_shift (liftLinks W)).map_eq)

/-- Independent coarse Haar links and independent fine Haar links give the
original fine Haar law after imposing the specified two-link products. -/
theorem fill_haar :
    MeasurePreserving (fun p : GaugeField N × GaugeField (N*2) => fill p.1 p.2)
      ((gaugeMeasure N).prod (gaugeMeasure (N*2))) (gaugeMeasure (N*2)) :=
  measurePreserving_snd.comp (apply_preserves.comp multiplier_preserves)

/-- The original two-link map has exactly product Haar law. -/
theorem links_haar :
    MeasurePreserving (fermionLinks (N:=N)) (gaugeMeasure (N*2)) (gaugeMeasure N) := by
  refine ⟨links_continuous.measurable,?_⟩
  have s := fill_haar (N:=N)
  calc
    _ = Measure.map fermionLinks
        (Measure.map (fun p => fill p.1 p.2) ((gaugeMeasure N).prod (gaugeMeasure (N*2)))) :=
      congrArg (Measure.map fermionLinks) s.map_eq.symm
    _ = Measure.map Prod.fst ((gaugeMeasure N).prod (gaugeMeasure (N*2))) := by
      rw [Measure.map_map links_continuous.measurable s.measurable]
      simp only [Function.comp_def,links_fill]
    _ = _ := measurePreserving_fst.map_eq

theorem integrate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : GaugeField (N*2) → E} (hf : Integrable f (gaugeMeasure (N*2))) :
    (∫ U, f U ∂gaugeMeasure (N*2)) =
      ∫ V, ∫ U, f (fill V U) ∂gaugeMeasure (N*2) ∂gaugeMeasure N := by
  have s := fill_haar (N:=N)
  have a := s.integrable_comp_of_integrable hf
  have b := integral_map (f:=f) s.measurable.aemeasurable
    (show AEStronglyMeasurable f _ from by rw [s.map_eq]; exact hf.aestronglyMeasurable)
  rw [s.map_eq] at b
  exact b.trans (integral_prod _ a)

end Paper.FermionFiber
end

/-! ## The induced density on the fermion links

The fine weight is integrated without dividing by its value or by
a determinant. In particular the formula includes singular overlaps.
-/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory
variable {N : ℕ+}

def density (w : Weight N) (V : GaugeField N) : ℝ :=
  ∫ U, w.density (fill V U) ∂gaugeMeasure (N*2)

lemma slice (V : GaugeField N) : Continuous (fill V) := by
  have f : Continuous (fun U : GaugeField (N*2) => (V,U)) :=
    continuous_const.prodMk continuous_id
  have g := (continuous_fill (N:=N)).comp f
  simpa only [Function.comp_def] using g

lemma slice_continuous (w : Weight N) (V : GaugeField N) :
    Continuous fun U => w.density (fill V U) :=
  w.continuous.comp (slice V)

lemma slice_integrable (w : Weight N) (V : GaugeField N) :
    Integrable (fun U => w.density (fill V U)) (gaugeMeasure (N*2)) :=
  integrableOn_univ.mp ((slice_continuous w V).continuousOn.integrableOn_compact isCompact_univ)

theorem density_continuous (w : Weight N) : Continuous (density w) := by
  have h := continuous_parametric_integral_of_continuous
    (μ:=gaugeMeasure (N*2)) (f:=fun V U => w.density (fill V U))
    (w.continuous.comp continuous_fill) isCompact_univ
  unfold density
  simpa only [Measure.restrict_univ] using h

lemma density_nonneg (w : Weight N) (V : GaugeField N) : 0 ≤ density w V :=
  integral_nonneg fun _ => w.nonneg _

/-- Exact positivity criterion, including boundary configurations. -/
theorem density_pos (w : Weight N) (V : GaugeField N) :
    0 < density w V ↔ ∃ U, fermionLinks U = V ∧ 0 < w.density U := by
  constructor
  · contrapose!
    intro h
    exact integral_nonpos fun U => h (fill V U) (links_fill V U)
  · rintro ⟨U,rfl,h⟩
    apply integral_pos_of_integrable_nonneg_nonzero (x:=U) (slice_continuous w _)
      (slice_integrable w _) (fun _ => w.nonneg _)
    rw [fill_links]
    exact h.ne'

lemma density_regular (w : Weight N) (V : GaugeField N) (h : density w V ≠ 0) :
    Regular V := by
  obtain ⟨U,rfl,hU⟩ := (density_pos w V).mp (lt_of_le_of_ne (density_nonneg w V) h.symm)
  exact w.regular _ hU.ne'

lemma density_free (w : Weight N) : 0 < density w (trivialField N) :=
  (density_pos w _).mpr ⟨_,links_trivial,w.free⟩

lemma density_gauge (w : Weight N) (t : Lattice N → SU2) (V : GaugeField N) :
    density w (gaugeTransform t V) = density w V := by
  let g : Lattice (N*2) → SU2 := Function.extend fineSite t (fun _ => 1)
  have h : g ∘ fineSite = t := funext (site_injective.extend_apply t (fun _ => 1))
  unfold density
  conv_lhs => rw [← (gauge_preserves g).integral_comp (gauge_embedding g)]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  have e := fill_gauge g V U
  rw [h] at e
  exact (congrArg w.density e).trans (w.invariant g _)

/-- With no fine observable the Pfaffian is evaluated only on the
fermion links, with the original spin structure and orientation. -/
theorem partition (β : ℝ) {c : SU2 → ℝ} (h : IsCutoff c) :
    latticeIntegral (N:=N) β c (fun _ => 1) =
      (∫ V, (density (wilsonFamily N β h) V : ℂ) * gluinoIntegral (opposite N) V 0 0
        ∂gaugeMeasure N) * massIntegral N := by
  rw [partition_function β h]
  congr 1
  let w := wilsonFamily N β h
  apply (integrate (functional_integrable w (opposite N) 0 0 (fun _ => 1) continuous_const)).trans
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  simp only [links_fill,mul_one,density,integral_mul_const,integral_complex_ofReal,w]

end Paper.FermionFiber
end

/-! ## The full source on a fiber, before any normalization -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Module
open scoped Matrix.Norms.L2Operator
variable {N : ℕ+} (w : Weight N)
variable {O : GaugeField (N*2) → Grassmann N}

/-- Integrate the coordinates of the observable in the fine Wilson law.
The formula for every linear functional below removes the choice of basis. -/
def source (O : GaugeField (N*2) → Grassmann N) (V : GaugeField N) : Grassmann N :=
  ∑ i, (∫ U, (w.density (fill V U) : ℂ) *
    (finBasis ℂ (Grassmann N)).coord i (O (fill V U)) ∂gaugeMeasure (N*2)) •
      finBasis ℂ (Grassmann N) i

lemma coefficient_integrable (h : Tame O) (V : GaugeField N) (φ : Grassmann N →ₗ[ℂ] ℂ) :
    Integrable (fun U => (w.density (fill V U) : ℂ) * φ (O (fill V U))) (gaugeMeasure (N*2)) := by
  obtain ⟨m,C,b⟩ := h φ
  have r := slice V
  exact (slice_integrable w V).ofReal.mul_bdd (m.comp r.measurable).aestronglyMeasurable
    (ae_of_all _ fun U => b (fill V U))

/-- Equality at every coarse configuration, including points where the
induced density vanishes. -/
theorem coefficient (h : Tame O) (V : GaugeField N) (φ : Grassmann N →ₗ[ℂ] ℂ) :
    φ (source w O V) =
      ∫ U, (w.density (fill V U) : ℂ) * φ (O (fill V U)) ∂gaugeMeasure (N*2) := by
  unfold source
  rw [map_sum]
  simp only [map_smul,smul_eq_mul,← integral_mul_const]
  rw [← integral_finsetSum _ (fun i _ =>
    (coefficient_integrable w h V ((finBasis ℂ (Grassmann N)).coord i)).mul_const
      (φ (finBasis ℂ (Grassmann N) i)))]
  refine integral_congr_ae (ae_of_all _ fun U => ?_)
  dsimp only
  rw [Tame.expand O φ (fill V U),Finset.mul_sum]
  simp only [smul_eq_mul,mul_assoc]

theorem coefficient_bound (h : Tame O) (V : GaugeField N)
    (φ : Grassmann N →ₗ[ℂ] ℂ) {C : ℝ} (b : ∀ U, ‖φ (O U)‖ ≤ C) :
    ‖φ (source w O V)‖ ≤ density w V * C := by
  rw [coefficient w h,density,← integral_mul_const]
  refine norm_integral_le_of_norm_le ((slice_integrable w V).mul_const C) (ae_of_all _ ?_)
  intro U
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (w.nonneg _)]
  exact mul_le_mul_of_nonneg_left (b _) (w.nonneg _)

lemma source_zero (h : Tame O) (V : GaugeField N) (v : density w V = 0) :
    source w O V = 0 := by
  apply (finBasis ℂ (Grassmann N)).ext_elem
  intro i
  obtain ⟨_,C,b⟩ := h ((finBasis ℂ (Grassmann N)).coord i)
  have a := coefficient_bound w h V _ b
  rw [v,zero_mul,norm_le_zero_iff] at a
  simpa using a

lemma source_on_links (F : GaugeField N → Grassmann N) (h : Tame (F ∘ fermionLinks))
    (V : GaugeField N) :
    source w (F ∘ fermionLinks) V = (density w V : ℂ) • F V := by
  apply (finBasis ℂ (Grassmann N)).ext_elem
  intro i
  have a := coefficient w h V ((finBasis ℂ (Grassmann N)).coord i)
  simp only [Function.comp_apply,links_fill,integral_mul_const,integral_complex_ofReal] at a
  change (finBasis ℂ (Grassmann N)).coord i _ = (finBasis ℂ (Grassmann N)).coord i _
  rw [a,map_smul,smul_eq_mul]
  rfl

lemma source_continuous (h : Smooth O) (φ : Grassmann N →ₗ[ℂ] ℂ) :
    Continuous fun V => φ (source w O V) := by
  obtain ⟨Ψ,s,e⟩ := h φ
  have q : Continuous fun U => φ (O U) := by simp only [e]; exact s.continuous.comp links_val
  have a := continuous_parametric_integral_of_continuous
    (μ:=gaugeMeasure (N*2)) (f:=fun V U => (w.density (fill V U) : ℂ) * φ (O (fill V U)))
    (((Complex.continuous_ofReal.comp w.continuous).mul q).comp continuous_fill) isCompact_univ
  simpa only [coefficient w h.tame,Measure.restrict_univ] using a

lemma source_tame (h : Tame O) : Tame (source w O) := by
  intro φ
  obtain ⟨m,C,b⟩ := h φ
  have a : Measurable fun p : GaugeField N × GaugeField (N*2) =>
      (w.density (fill p.1 p.2) : ℂ) * φ (O (fill p.1 p.2)) :=
    (((Complex.continuous_ofReal.comp w.continuous).measurable).mul m).comp continuous_fill.measurable
  constructor
  · simp only [coefficient w h]
    exact a.stronglyMeasurable.integral_prod_right'.measurable
  · have dc : Continuous fun V => density w V * C := (density_continuous w).mul continuous_const
    obtain ⟨D,d⟩ := continuous_bounded (Complex.continuous_ofReal.comp dc)
    refine ⟨D,fun V => (coefficient_bound w h V φ b).trans ?_⟩
    apply le_trans _ (d V)
    rw [Function.comp_apply,Complex.norm_real]
    exact le_abs_self _

end Paper.FermionFiber
end

/-! ## The occupied Grassmann integral in the fermion link variables -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Module
open scoped ComplexOrder
variable {N : ℕ+} {c : SU2 → ℝ}

/-- The linear functional used on the entire ordered source at fixed links. -/
def evaluate (V : GaugeField N) : Grassmann N →ₗ[ℂ] ℂ :=
  berezin.comp (LinearMap.mulLeft ℂ
    (gaussian (onSpin chargeConj * overlap (opposite N) V)))

theorem on_fiber (w : Weight N) {O : GaugeField (N*2) → Grassmann N} (t : Tame O)
    (V : GaugeField N) :
    evaluate V (source w O V) =
      ∫ U, (w.density (fill V U) : ℂ) * evaluate (fermionLinks (fill V U)) (O (fill V U))
        ∂gaugeMeasure (N*2) := by
  simp only [links_fill,coefficient w t]

theorem finite_integral (β : ℝ) (h : IsCutoff c)
    {O : GaugeField (N*2) → Grassmann N} (t : Tame O) :
    Integrable (fun V => evaluate V (source (wilsonFamily N β h) O V)) (gaugeMeasure N) ∧
    latticeIntegral β c O =
      ∫ V, evaluate V (source (wilsonFamily N β h) O V) ∂gaugeMeasure N := by
  have a := (step03 (N:=N)).2.2.2 β c h O t
  have e : (fun V => evaluate V (source (wilsonFamily N β h) O V)) =
      fun V => ∫ U, (wilsonWeight β c (fill V U) : ℂ) *
        evaluate (fermionLinks (fill V U)) (O (fill V U)) ∂gaugeMeasure (N*2) :=
    funext (on_fiber _ t)
  rw [e]
  exact ⟨((fill_haar (N:=N)).integrable_comp_of_integrable a).integral_prod_left,integrate a⟩

theorem denominator (β : ℝ) (h : IsCutoff c) :
    0 < (∫ V, (density (wilsonFamily N β h) V : ℂ) * gluinoIntegral (opposite N) V 0 0
      ∂gaugeMeasure N) := by
  have a := ((step03 (N:=N)).2.2.1 β c h).2.1
  rwa [partition β h,mul_div_assoc,div_self mass_ne,mul_one] at a

/-- The normalization is fixed by the same Berezin orientation for all sources. -/
theorem expectation_eq (β : ℝ) (h : IsCutoff c)
    {O : GaugeField (N*2) → Grassmann N} (t : Tame O) :
    expectation β c O =
     (∫ V, evaluate V (source (wilsonFamily N β h) O V) ∂gaugeMeasure N) /
      ((∫ V, (density (wilsonFamily N β h) V : ℂ) * gluinoIntegral (opposite N) V 0 0
          ∂gaugeMeasure N) * massIntegral N) := by
  rw [expectation,(finite_integral β h t).2,partition β h]

end Paper.FermionFiber
end

/-! ## Gauge tests for the original massless vacuum in the fermion-link variables -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Filter Matrix
open scoped Topology Matrix.Norms.L2Operator ComplexOrder
variable {N : ℕ+}

/-- The density before normalization, including the original oriented Pfaffian. -/
def occupied (w : Weight N) (V : GaugeField N) : ℝ :=
  density w V * (gluinoIntegral (opposite N) V 0 0).re

lemma occupied_nonneg (w : Weight N) (V : GaugeField N) : 0 ≤ occupied w V := by
  by_cases h : density w V = 0
  · simp [occupied,h]
  exact mul_nonneg (density_nonneg _ _)
    (Complex.le_def.mp (gluino_nonneg _ V (density_regular w V h))).1

lemma occupied_continuous (w : Weight N) {V : GaugeField N} (p : 0 < density w V) :
    ContinuousAt (occupied w) V := by
  have e := (density_continuous w).continuousAt.eventually_ne p.ne'
  have u : {V : GaugeField N | Regular V} ∈ 𝓝 V := e.mono (fun U h => density_regular w U h)
  exact (density_continuous w).continuousAt.mul (Complex.continuous_re.continuousAt.comp
    ((integral_continuous (opposite N) 0 0).continuousAt u))

lemma occupied_integrable (w : Weight N) : Integrable (occupied w) (gaugeMeasure N) := by
  have k : ContinuousOn (occupied w) {V | Regular V} :=
    (density_continuous w).continuousOn.mul (Complex.continuous_re.comp_continuousOn
      (integral_continuous (opposite N) 0 0))
  refine (integrableOn_iff_integrable_of_support_subset ?_).mp
    (k.integrableOn_compact regular_closed.isCompact)
  intro V h
  exact density_regular w V fun e => h (by simp [occupied,e])

lemma occupied_eval (w : Weight N) (V : GaugeField N) :
    (density w V : ℂ) * evaluate V 1 = (occupied w V:ℂ) * massIntegral N := by
  by_cases d : density w V = 0
  · simp [occupied,d]
  have z := density_regular w V d
  have q := gluino_berezin (opposite N) V z 0
  rw [massless] at q
  have r := Complex.conj_eq_iff_re.mp (gluino_real (opposite N) V z 0)
  simp only [evaluate,LinearMap.comp_apply,LinearMap.mulLeft_apply]
  rw [mul_one,q,occupied,Complex.ofReal_mul,r,mul_assoc]

variable {c : SU2 → ℝ} (β : ℝ) (h : IsCutoff c)

lemma gauge_test (F : GaugeField N → ℝ) (q : Continuous F) :
    latticeIntegral β c (fun U => (F (fermionLinks U):ℂ) • (1:Grassmann N)) =
      ((∫ V, F V * occupied (wilsonFamily N β h) V ∂gaugeMeasure N : ℝ):ℂ) *
        massIntegral N := by
  let w := wilsonFamily N β h
  let G := fun V => (F V:ℂ) • (1:Grassmann N)
  have g := Complex.continuous_ofReal.comp (q.comp (links_continuous (N:=N)))
  have r : Tame (G ∘ fermionLinks) :=
    (tame_const _).smul g.measurable (continuous_bounded g)
  change latticeIntegral β c (G ∘ fermionLinks) = _
  rw [(finite_integral β h r).2,←integral_complex_ofReal,←integral_mul_const]
  refine integral_congr_ae (ae_of_all _ fun V => ?_)
  change evaluate V (source w (G ∘ fermionLinks) V) = _
  rw [source_on_links w G r]
  unfold G
  simp only [map_smul,smul_eq_mul,Complex.ofReal_mul]
  rw [mul_left_comm,occupied_eval, mul_assoc]

lemma occupied_pos :
    0 < ∫ V, occupied (wilsonFamily N β h) V ∂gaugeMeasure N := by
  have a := ((step03 (N:=N)).2.2.1 β c h).2.1
  have k := gauge_test β h (fun _ : GaugeField N => 1) continuous_const
  simp only [Complex.ofReal_one,one_smul,one_mul] at k
  rw [k,mul_div_assoc,div_self mass_ne,mul_one] at a
  exact (Complex.lt_def.mp a).1

theorem gauge_expectation (F : GaugeField N → ℝ) (q : Continuous F) :
    expectation β c (fun U => (F (fermionLinks U):ℂ) • (1:Grassmann N)) =
      (((∫ V, F V * occupied (wilsonFamily N β h) V ∂gaugeMeasure N) /
        (∫ V, occupied (wilsonFamily N β h) V ∂gaugeMeasure N) : ℝ):ℂ) := by
  have k := gauge_test β h (fun _ : GaugeField N => 1) continuous_const
  simp only [Complex.ofReal_one,one_smul,one_mul] at k
  rw [expectation,gauge_test β h F q,k,mul_div_mul_right _ _ mass_ne,Complex.ofReal_div]

end Paper.FermionFiber
end

/-! ## Source transport for the correlations of the target theorem -/
noncomputable section
namespace Paper.FermionFiber
open MeasureTheory Matrix
variable {N : ℕ+} {k : ℕ}

/-- Keep the order of multiplication, the fine plaquettes, and the original
constant in each chiral bilinear. -/
def insertion (Z : Matrix Field Field ℂ) (l : Fin k → Field) (x : Fin k → Lattice N)
    (U : GaugeField (N*2)) : Grassmann N :=
  (List.ofFn fun j => ∑ m, Z (l j) m • latticeField (x j) U m).prod

lemma smooth_ordered (F : Fin k → GaugeField (N*2) → Grassmann N) (h : ∀ i, Smooth (F i)) :
    Smooth fun U => (List.ofFn fun i => F i U).prod := by
  induction k with
  | zero =>
    simp only [List.ofFn_zero,List.prod_nil]
    exact smooth_const _
  | succ k ih =>
    simp only [List.ofFn_succ,List.prod_cons]
    exact (h 0).mul (ih (fun i => F i.succ) (fun i => h _))

lemma insertion_smooth (Z : Matrix Field Field ℂ) (l : Fin k → Field) (x : Fin k → Lattice N) :
    Smooth (insertion Z l x) :=
  smooth_ordered (fun j U => ∑ m, Z (l j) m • latticeField (x j) U m) fun j =>
    Smooth.sum _ fun m => (smooth_const (Z (l j) m)).smul (field_smooth (x j) m)

theorem correlation (a β : ℝ) {c : SU2 → ℝ} (h : IsCutoff c)
    (Z : Matrix Field Field ℂ) (l : Fin k → Field) (f : (Fin k → Space) → ℂ) :
    latticeCorrelation (N:=N) a β c Z l f =
      ∑ x : Fin k → Lattice N, (a:ℂ)^(4*k) * f (fun j => position a (x j)) *
        ((∫ V, evaluate V (source (wilsonFamily N β h) (insertion Z l x) V) ∂gaugeMeasure N) /
          ((∫ V, (density (wilsonFamily N β h) V : ℂ) * gluinoIntegral (opposite N) V 0 0
            ∂gaugeMeasure N) * massIntegral N)) := by
  unfold latticeCorrelation
  refine Finset.sum_congr rfl fun x _ => ?_
  exact congrArg (fun z => (a:ℂ)^(4*k) * f (fun j => position a (x j)) * z)
    (expectation_eq β h (insertion_smooth Z l x).tame)

end Paper.FermionFiber
end
