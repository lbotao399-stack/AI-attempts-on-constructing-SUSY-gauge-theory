import GramLinearity
import ProductPSD
import RPLimit
import PhysicalScalarLawsLimit

/-! Extend actual product-profile corrected reflection positivity on the
same existing continuous hierarchy to all joint Schwartz halfword tests.
The only new analytical input is the unrestricted compact product density
proposition of the pinned Schwartz kernel donor. -/
set_option autoImplicit false
noncomputable section
open scoped Topology SchwartzMap InnerProductSpace BigOperators Matrix ComplexOrder
open Filter Set Step18.Canonical Step17Prep.Product YM.Analysis
namespace Step17Prep.JointDensity

abbrev HalfProducts (axis : Fin 4) (u : ℝ) (k : ℕ) := ↥(HalfProductSet axis u k)

/-- Every generator of the donor positive product span uses the original
product-profile positive word, never a new Gram matrix. -/
def witness {axis : Fin 4} {u : ℝ} {k : ℕ} (a : Fin k → Paper.Field)
    (p : HalfProducts axis u k) : Half axis u :=
  (halfProduct_toHalf axis u a p.val p.property).choose

theorem witness_word {axis : Fin 4} {u : ℝ} {k : ℕ} (a : Fin k → Paper.Field)
    (p : HalfProducts axis u k) : (toHalf (witness a p)).val = ⟨k,a,p.val⟩ :=
  (halfProduct_toHalf axis u a p.val p.property).choose_spec

variable (S : Hierarchy) (axis : Fin 4) (u : ℝ)

abbrev ProductKernel := fun w v : Half axis u => halfGram S actualJointTensor targetLabelReflection axis u (toHalf w) (toHalf v)

def testSum {k : ℕ} (c : HalfProducts axis u k →₀ ℂ) : JointTest k :=
  Finsupp.linearCombination ℂ Subtype.val c

def vectorSum (G : YM.Kernel.Gram (ProductKernel S axis u)) {k : ℕ}
    (a : Fin k → Paper.Field) (c : HalfProducts axis u k →₀ ℂ) : G.H :=
  Finsupp.linearCombination ℂ (fun p => G.plant (witness a p)) c

/-- Inner product of actual finite product-word sums is precisely the
sourceGram on the two corresponding sums of literal joint tests, by
sesquilinearity. Finsupp retains arbitrary complex coefficients. -/
theorem vectorSum_measure (G : YM.Kernel.Gram (ProductKernel S axis u)) {k l : ℕ}
    (a : Fin k → Paper.Field) (b : Fin l → Paper.Field)
    (c : HalfProducts axis u k →₀ ℂ) (d : HalfProducts axis u l →₀ ℂ) :
    inner ℂ (vectorSum S axis u G a c) (vectorSum S axis u G b d) =
      sourceGram S actualJointTensor targetLabelReflection axis u ⟨k,a,testSum axis u c⟩ ⟨l,b,testSum axis u d⟩ := by
  classical
  unfold vectorSum testSum
  simp only [Finsupp.linearCombination_apply,Finsupp.sum,sum_inner,inner_sum,inner_smul_left,inner_smul_right]
  change _ = gramLeft S axis u ⟨l,b,∑ q ∈ d.support,d q • q.val⟩ k a (∑ p ∈ c.support,c p • p.val)
  rw [map_sum]
  simp only [map_smulₛₗ,smul_eq_mul,gramLeft_apply]
  conv_lhs =>
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p hp
  change _ = (starRingEnd ℂ) (c p) * gramRight S axis u ⟨k,a,p.val⟩ l b (∑ q ∈ d.support,d q • q.val)
  rw [map_sum,Finset.mul_sum]
  simp only [map_smul,smul_eq_mul,gramRight_apply]
  apply Finset.sum_congr rfl
  intro q hq
  rw [G.measure]
  change _ * (_ * sourceGram S actualJointTensor targetLabelReflection axis u
    (toHalf (witness a p)).val (toHalf (witness b q)).val) = _
  rw [witness_word,witness_word]
  ring

/-- Positivity on the entire finite span, allowing each test its own arity
and labels. The proof represents sums in the original product-kernel Hilbert
host, hence requires no global Riesz/extension hypothesis for the vectors. -/
theorem span_jointPSD (hP : NNKernel (ProductKernel S axis u))
    {m : ℕ} (k : Fin m → ℕ) (a : ∀i,Fin (k i)→Paper.Field)
    (f : ∀i, JointTest (k i))
    (hf : ∀i, f i ∈ Submodule.span ℂ (HalfProductSet axis u (k i))) :
    (Matrix.of (fun i j => sourceGram S actualJointTensor targetLabelReflection axis u
      ⟨k i,a i,f i⟩ ⟨k j,a j,f j⟩)).PosSemidef := by
  classical
  obtain ⟨G⟩ := YM.Kernel.host hP
  have he (i : Fin m) : ∃ c : HalfProducts axis u (k i) →₀ ℂ, testSum axis u c = f i :=
    (Finsupp.mem_span_iff_linearCombination ℂ _ _).mp (hf i)
  choose c hc using he
  have hh := Matrix.posSemidef_gram ℂ (fun i => vectorSum S axis u G (a i) (c i))
  have hmat : Matrix.gram ℂ (fun i => vectorSum S axis u G (a i) (c i)) =
      Matrix.of (fun i j => sourceGram S actualJointTensor targetLabelReflection axis u
        ⟨k i,a i,f i⟩ ⟨k j,a j,f j⟩) := by
    ext i j
    rw [Matrix.gram_apply, vectorSum_measure]
    simp only [hc]
    rfl
  rw [hmat] at hh
  exact hh

/-- Full arbitrary jointly smeared strict-half reflection positivity for
this same hierarchy, if its actual canonical product kernel is positive.
Unrestricted donor density is the sole remaining density hypothesis. -/
theorem jointPSD_of_product (hD : ProductDensity) (hP : NNKernel (ProductKernel S axis u)) :
    NNKernel (halfGram S actualJointTensor targetLabelReflection axis u) := by
  intro m w
  let k (i : Fin m) := (w i).val.length
  let a (i : Fin m) := (w i).val.labels
  let f (i : Fin m) := (w i).val.test
  have hd (i : Fin m) : f i ∈ closure (Submodule.span ℂ (HalfProductSet axis u (k i)) : Set (JointTest (k i))) :=
    half_span_closure hD axis u (f i) (w i).property
  have he (i : Fin m) : ∃ fs : ℕ → JointTest (k i),
      (∀ n, fs n ∈ Submodule.span ℂ (HalfProductSet axis u (k i))) ∧ Tendsto fs atTop (𝓝 (f i)) :=
    mem_closure_iff_seq_limit.mp (hd i)
  choose fs hs ht using he
  let P (n : ℕ) : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun i j =>
    sourceGram S actualJointTensor targetLabelReflection axis u ⟨k i,a i,fs i n⟩ ⟨k j,a j,fs j n⟩
  apply Step18Prep.finitePSD_limit P
  · intro n
    exact span_jointPSD S axis u hP k a (fun i => fs i n) (fun i=>hs i n)
  · intro i j
    exact sourceGram_tendsto S targetLabelReflection axis u (a i) (a j) (ht i) (ht j)

/-- End-to-end conditional receiver from the actual finite scalar record and
its common corrected source limits, not a new assumed product PSD kernel. -/
theorem jointPSD_from_finite_laws (S' : Hierarchy) (D : Step17Prep.Exponent.Coeff Letter)
    (hD : ProductDensity)
    (hpos : NNKernel (halfGram S actualJointTensor targetLabelReflection axis u))
    (s : Step17Prep.Exponent.TwoStageScalarLimits grade D (wordEval S) (wordEval S'))
    (hdiag : ∀ p n, DiagonalExponent (s.cutoff p n).delta)
    (hreflection : ∀ p n, Step17Prep.Exponent.Reflects (reflectLetter axis u) (s.cutoff p n).delta) :
    NNKernel (halfGram S' actualJointTensor targetLabelReflection axis u) :=
  jointPSD_of_product S' axis u hD
    (actualExp_PSD_from_finite_laws S S' axis u D hpos s hdiag hreflection)

#print axioms vectorSum_measure
#print axioms span_jointPSD
#print axioms jointPSD_of_product
#print axioms jointPSD_from_finite_laws
end Step17Prep.JointDensity
