import Su2Exchange.GaugeLaw

/-! Exact counts of the tree variables and remaining Haar variables per cell. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


open XuGap.Su2Construction.Block XuGap.Su2Construction.Schur XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}

/-- The previous coordinates of the endpoint may be arbitrary. The
coordinate along the link is zero or one and every later coordinate vanishes. -/
abbrev Prefix := Fin 2 ⊕ (Fin 3 × Fin 2) ⊕ (Fin 3 × Fin 3 × Fin 2) ⊕
  (Fin 3 × Fin 3 × Fin 3 × Fin 2)

def prefixLink (x : Site n) : Prefix → Trunk n
  | .inl i =>
    ⟨twig x 0 0 i.castSucc (by fin_cases i <;> decide),on_forest _ _ _ _ _⟩
  | .inr (.inl (a,i)) =>
    ⟨twig x (a,0,0,0) 1 i.castSucc (by fin_cases i <;> decide),on_forest _ _ _ _ _⟩
  | .inr (.inr (.inl (a,b,i))) =>
    ⟨twig x (a,b,0,0) 2 i.castSucc (by fin_cases i <;> decide),on_forest _ _ _ _ _⟩
  | .inr (.inr (.inr (a,b,c,i))) =>
    ⟨twig x (a,b,c,0) 3 i.castSucc (by fin_cases i <;> decide),on_forest _ _ _ _ _⟩

theorem prefix_surjective (n : ℕ) :
    Function.Surjective (fun z : Site n × Prefix => prefixLink z.1 z.2) := by
  rintro ⟨e,he⟩
  obtain ⟨x,⟨a,b,c,d⟩,μ,i,hi,rfl⟩ := (mem_filter.mp he).2
  let j : Fin 2 := ⟨i.val,by omega⟩
  fin_cases μ
  · exact ⟨(x,.inl j),rfl⟩
  · exact ⟨(x,.inr (.inl (a,j))),rfl⟩
  · exact ⟨(x,.inr (.inr (.inl (a,b,j)))),rfl⟩
  exact ⟨(x,.inr (.inr (.inr (a,b,c,j)))),rfl⟩

theorem prefix_injective (n : ℕ) :
    Function.Injective (fun z : Site n × Prefix => prefixLink z.1 z.2) := by
  rintro ⟨x,p⟩ ⟨y,q⟩ h
  have he := congrArg (fun e : Trunk n => e.val.val) h
  rcases p with i|⟨a,i⟩|⟨a,b,i⟩|⟨a,b,c,i⟩ <;>
    rcases q with j|⟨d,j⟩|⟨d,t,j⟩|⟨d,t,v,j⟩ <;>
    simp [prefixLink,twig,stem,cursor] at he ⊢ <;> exact he

theorem branch_count (n : ℕ) :
    Fintype.card (Trunk n) = 80 * Fintype.card (Site n) ∧
    Fintype.card (Remaining n) = 240 * Fintype.card (Site n) := by
  have ht := Fintype.card_congr
    (Equiv.ofBijective _ ⟨prefix_injective n,prefix_surjective n⟩)
  have h := Fintype.card_subtype_compl (fun e : Free n => e ∈ forest n)
  rw [free_count] at h
  simp only [Prefix,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin] at ht
  change Fintype.card (Remaining n) = 320 * Fintype.card (Site n) - Fintype.card (Trunk n) at h
  simp only [Site,Fintype.card_prod,Fintype.card_fin] at h ⊢
  omega

end XuGap.Su2Construction.Exchange
end

/-! Exact tensorization and normalization of the complex covariance, allowing singular fieldwise kernels. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


variable {Y : Type} [MeasurableSpace Y]

variable [Fintype E] {γ : Measure Y} [SigmaFinite γ]
    {b : E → (I → Y) → ℝ}
    {f g : (I → Y) → ℂ}

/-- The unnormalized single field evaluation. -/
def integralOf (γ : Measure Y) (b : E → (I → Y) → ℝ) (f : (I → Y) → ℂ) :=
  ∫ w, (full b w:ℂ) * f w ∂reference I γ

def normalizer (γ : Measure Y) (b : E → (I → Y) → ℝ) :=
  Complex.ofReal (∫ w, full b w ∂reference I γ)

def present (γ : Measure Y) (b : E → (I → Y) → ℝ) (f : (I → Y) → ℂ) :=
  Integrable (fun w => (full b w:ℂ) * f w) (reference I γ)

omit [DecidableEq I] in
theorem expanded (hb : Integrable (full b) (reference I γ))
    (hf : present γ b f) (hg : present γ b g) (hfg : present γ b (fun w => f w * g w)) :
    Integrable (numerator b f g) (two I γ) ∧
    (∫ z, numerator b f g z ∂two I γ) =
      2 * (integralOf γ b (fun w => f w * g w) * normalizer γ b -
        integralOf γ b f * integralOf γ b g) := by
  let F := fun w => (full b w:ℂ) * f w
  let G := fun w => (full b w:ℂ) * g w
  let P := fun w => (full b w:ℂ) * (f w * g w)
  let Q := fun w => (full b w:ℂ)
  have hp : Integrable P (reference I γ) := hfg
  have hq : Integrable Q (reference I γ) := hb.ofReal
  have hF : Integrable F (reference I γ) := hf
  have hG : Integrable G (reference I γ) := hg
  have h₁ := hp.mul_prod hq
  have h₂ := hq.mul_prod hp
  have h₃ := hF.mul_prod hG
  have h₄ := hG.mul_prod hF
  have he : numerator b f g = fun z =>
      (P z.1 * Q z.2 + Q z.1 * P z.2) - (F z.1 * G z.2 + G z.1 * F z.2) := by
    funext z
    simp only [numerator,donor,Complex.ofReal_mul,F,G,P,Q]
    ring
  rw [he]
  refine ⟨(h₁.add h₂).sub (h₃.add h₄),?_⟩
  unfold two
  dsimp only
  erw [MeasureTheory.integral_sub (h₁.add h₂) (h₃.add h₄)]
  simp only [Pi.add_apply]
  rw [MeasureTheory.integral_add h₁ h₂,MeasureTheory.integral_add h₃ h₄,integral_prod_mul P Q,integral_prod_mul Q P,
    integral_prod_mul F G,integral_prod_mul G F]
  have hx : (∫ w, Q w ∂reference I γ) = normalizer γ b := integral_complex_ofReal
  rw [hx]
  change integralOf γ b (fun w => f w * g w) * normalizer γ b +
      normalizer γ b * integralOf γ b (fun w => f w * g w) -
      (integralOf γ b f * integralOf γ b g + integralOf γ b g * integralOf γ b f) = _
  ring

omit [DecidableEq I] in
theorem quotient (hb : Integrable (full b) (reference I γ))
    (hf : present γ b f) (hg : present γ b g) (hfg : present γ b (fun w => f w * g w)) :
    (∫ z, numerator b f g z ∂two I γ) / (normalizer γ b)^2 =
      2 * (integralOf γ b (fun w => f w * g w) / normalizer γ b -
        integralOf γ b f / normalizer γ b * (integralOf γ b g / normalizer γ b)) := by
  rw [(expanded hb hf hg hfg).2]
  by_cases hz : normalizer γ b = 0
  · simp [hz]
  field_simp
  ring

end XuGap.Su2Construction.Exchange
end

/-! Transfer the exact probability law and arbitrary continuous extensions of the physical Schur coefficients. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


open XuGap.Su2Construction.Block XuGap.Su2Construction.Schur XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}

variable {Y : Type} [MeasurableSpace Y]

variable [Fintype E] {γ : Measure Y} [SigmaFinite γ]
    {b : E → (I → Y) → ℝ}
    {f g : (I → Y) → ℂ}

variable [NeZero n] {β m M : ℝ} {V : Config n} {d : Network.Window}
    {P : (I → Y) → Remaining n → SU2}
    {f₁ f₂ : (Remaining n → SU2) → ℂ}

def sliceWeight (β m : ℝ) (V : Config n) (z : Remaining n → SU2) :=
  density β m (slice V z)

/-- Exact disintegration for all continuous tests on the compact slice.
The positive constant is the common change of normalization. -/
structure Transfer (γ : Measure Y) (b : E → (I → Y) → ℝ)
    (P : (I → Y) → Remaining n → SU2) (β m : ℝ) (V : Config n) (c : ℝ) : Prop where
  scale : 0 < c
  finite : Integrable (full b) (reference I γ)
  change : ∀ f : (Remaining n → SU2) → ℂ, Continuous f →
    present γ b (fun w => f (P w)) ∧
    integralOf γ b (fun w => f (P w)) =
      (c:ℂ) * ∫ z, (sliceWeight β m V z:ℂ) * f z ∂productHaar (Remaining n)

theorem slice_partition (he : Even n) (β m : ℝ) (V : Config n) :
    partition β m V = ∫ z, sliceWeight β m V z ∂productHaar (Remaining n) :=
  fixed_integral he β m V (fun r _ => r)
    (((Quartic.density_continuous n β m).comp (slice_continuous V)).aestronglyMeasurable)

def Represents (β m : ℝ) (V : Config n) (F : Op n → ℂ) (f : (Remaining n → SU2) → ℂ) : Prop :=
  Continuous f ∧ ∀ z, gaugeDensity β (slice V z) ≠ 0 → f z = F (responseMatrix β m (slice V z))

theorem represents_product {F G : Op n → ℂ}
    (hf : Represents β m V F f₁) (hg : Represents β m V G f₂) :
    Represents β m V (fun A => F A * G A) (fun z => f₁ z * f₂ z) :=
  ⟨hf.1.mul hg.1,fun z hz => congrArg₂ (· * ·) (hf.2 z hz) (hg.2 z hz)⟩

theorem slice_raw (he : Even n) {F : Op n → ℂ} (hf : Represents β m V F f₁) :
    (∫ z, (sliceWeight β m V z:ℂ) * f₁ z ∂productHaar (Remaining n)) =
    integrateFiber (fun U => (density β m U:ℂ) * F (responseMatrix β m U)) V := by
  have hint : AEStronglyMeasurable (fun z => (sliceWeight β m V z:ℂ) * f₁ z)
      (productHaar (Remaining n)) :=
    ((Complex.continuous_ofReal.comp ((Quartic.density_continuous n β m).comp
      (slice_continuous V))).mul hf.1).aestronglyMeasurable
  rw [← (fixed_measure V).map_eq] at hint ⊢
  rw [integral_map (fixed_measure V).measurable.aemeasurable hint,integrateFiber]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro w
  dsimp only [sliceWeight]
  by_cases h : gaugeDensity β (slice V (flatten V w)) ≠ 0
  · rw [hf.2 _ h,(slice_law he β m V w).1,(slice_law he β m V w).2]
  have hz : density β m (slice V (flatten V w)) = 0 := by simp [density,not_ne_iff.mp h]
  rw [← (slice_law he β m V w).1,hz,Complex.ofReal_zero,zero_mul,zero_mul]

end XuGap.Su2Construction.Exchange
end

/-! The numerator and the positive normalization come from the same pushforward. No estimate is assumed on the covariance. -/
noncomputable section
open MeasureTheory Finset Filter
open scoped BigOperators
namespace XuGap.Su2Construction.Exchange
set_option maxHeartbeats 650000
set_option maxRecDepth 3000

variable {I E : Type} [Fintype I] [DecidableEq I]


open XuGap.Su2Construction.Block XuGap.Su2Construction.Schur XuGap.Su2Construction.Quartic
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 ActualFiniteBerezinU01
open SeaRoots OriginalMeasure OriginalMeasure.Occupied WardGram
open ActualU1GaugeAdmissionU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
open scoped Classical Matrix Matrix.L2OpNorm ComplexConjugate
attribute [local instance] slot_nonzero
variable {n : ℕ}

variable {Y : Type} [MeasurableSpace Y]

variable [Fintype E] {γ : Measure Y} [SigmaFinite γ]
    {b : E → (I → Y) → ℝ}
    {f g : (I → Y) → ℂ}

variable [NeZero n] {β m M : ℝ} {V : Config n} {d : Network.Window}
    {P : (I → Y) → Remaining n → SU2}
    {f₁ f₂ : (Remaining n → SU2) → ℂ}

variable {c : ℝ}

omit [DecidableEq I] [SigmaFinite γ] in
theorem transfer_partition (he : Even n) (h : Transfer γ b P β m V c) :
    (∫ w, full b w ∂reference I γ) = c * partition β m V := by
  have hx := (h.change (fun _ => 1) continuous_const).2
  apply Complex.ofReal_injective
  rw [slice_partition he]
  simpa only [integralOf,mul_one,integral_complex_ofReal,Complex.ofReal_mul] using hx

omit [DecidableEq I] [SigmaFinite γ] in
theorem transfer_expectation (he : Even n) (h : Transfer γ b P β m V c)
    {F : Op n → ℂ} (hf : Represents β m V F f₁) :
    integralOf γ b (fun w => f₁ (P w)) / normalizer γ b =
      expectation β m V (fun U => F (responseMatrix β m U)) := by
  rw [(h.change _ hf.1).2,slice_raw he hf,normalizer,transfer_partition he h,Complex.ofReal_mul,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr h.scale.ne')]
  rfl

omit [DecidableEq I] in
theorem transfer_pair (he : Even n) (h : Transfer γ b P β m V c)
    (i j k l : Slot n) (hf : Represents β m V (fun A => A i j) f₁)
    (hg : Represents β m V (fun A => A k l) f₂) :
    Integrable (numerator b (fun w => f₁ (P w)) (fun w => f₂ (P w))) (two I γ) ∧
    (∫ z, numerator b (fun w => f₁ (P w)) (fun w => f₂ (P w)) z ∂two I γ) /
      (normalizer γ b)^2 = 2 * pairCov β m V i j k l := by
  have hfg := represents_product hf hg
  have h1 := (h.change _ hf.1).1
  have h2 := (h.change _ hg.1).1
  have h3 := (h.change _ hfg.1).1
  refine ⟨(expanded h.finite h1 h2 h3).1,?_⟩
  rw [quotient h.finite h1 h2 h3,transfer_expectation he h hf,transfer_expectation he h hg]
  have h4 := transfer_expectation he h hfg
  rw [h4]
  rfl

end XuGap.Su2Construction.Exchange
end
