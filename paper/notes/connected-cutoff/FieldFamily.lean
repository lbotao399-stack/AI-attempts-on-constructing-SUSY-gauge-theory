import FieldTensor
import FieldParity

/-! # The full massless reflected form on finite families of smeared fields

The family may contain both parities and arbitrarily many different
ranks, including zero. Each test already incorporates its complex
coefficient. The positive test support is enforced on the actual
nonzero terms. No gauge transformation or change of law is used.
-/
namespace Paper.Reflection
open ConnectedCutoff MeasureTheory
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (Z : Matrix Field Field ℂ)
variable (hZ : ∀ m a : Field, ¬ (m.fermionic ↔ a.fermionic) → Z m a = 0)
variable (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)

include hZ in
theorem adjointProduct_parity (v : List (Lattice N × Field)) (U : GaugeField (N*2)) :
    GrassParity (productParity v) (adjointProduct cut Z v U) := by
  induction v with
  | nil => exact GrassParity.one
  | cons p v ih =>
    have he : adjointProduct cut Z (p::v) U =
        adjointProduct cut Z v U * adjointMixedField cut Z p.1 U p.2 := by
      simp [adjointProduct]
    rw [he,show productParity (p::v) = (productParity v ^^ fieldParity p.2) from
      Bool.xor_comm _ _]
    exact ih.mul ((reflectedMixedField_parity cut Z hZ p.1 U p.2).scale _)

include hZ hw in
theorem expectation_graded_adjoint {ι : Type*} (s : Finset ι)
    (l : ι → List (Lattice N × Field)) (d : ι → ℂ) :
    expectation β w (gradedFieldProductsPair cut Z s l (fun i => ContinuousMap.const _ (d i))) =
      ∑ i ∈ s, ∑ j ∈ s, (star (d i) * d j) *
        expectation β w (fun U => fieldProduct Z (l j) U * adjointProduct cut Z (l i) U) := by
  let K (i j : ι) := (star (d i) * d j) *
    expectation β w (fun U => fieldProduct Z (l j) U * adjointProduct cut Z (l i) U)
  have hs (b : Bool) : ∀ i ∈ parityBlock s l b, productParity (l i) = b :=
    fun _ hi => ((parityBlock_mem s l).mp hi).2
  have he (b : Bool) :
      expectation β w (fieldProductsPair cut Z (parityBlock s l b) l
        (fun i => ContinuousMap.const _ (d i)) b) =
      ∑ i ∈ parityBlock s l b, ∑ j ∈ s, K i j := by
    rw [expectation_fieldProductsPair cut Z hZ _ _ _ (hs b) β hw d]
    refine Finset.sum_congr rfl fun i hi => ?_
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hn => ?_
    have hne : productParity (l j) ≠ productParity (l i) :=
      fun h => hn (Finset.mem_filter.mpr ⟨hj,h.trans (hs b i hi)⟩)
    rw [expectation_cross_zero β w (fieldProduct_parity Z hZ (l j))
      (adjointProduct_parity cut Z hZ (l i)) hne,mul_zero]
  rw [gradedFieldProductsPair_expectation cut Z hZ β w _ _ _ hw,he,he]
  simpa [parityBlock,K] using
    (Finset.sum_filter_add_sum_filter_not s (fun i => productParity (l i) = false)
      (fun i => ∑ j ∈ s, K i j))

variable {ι : Type*} [Fintype ι] {k : ι → ℕ} (m : ∀ i, Fin (k i) → Field)
    (f : ∀ i, (Fin (k i) → Space) → ℂ) (a : ℝ)

abbrev FamilySites (N : ℕ+) (k : ι → ℕ) := Σ i, Fin (k i) → Lattice N

def familyWeight (p : FamilySites N k) : ℂ :=
  (a : ℂ)^(4*k p.1) * f p.1 (fun j => position a (p.2 j))

def familySupport (N : ℕ+) : Finset (FamilySites N k) :=
  Finset.univ.filter (fun p => familyWeight f a p ≠ 0)

def familyWord (p : FamilySites N k) : List (Lattice N × Field) := siteWord p.2 (m p.1)

def pairedFamily (U : GaugeField (N*2)) : Grassmann N :=
  gradedFieldProductsPair (opposite N) Z (familySupport f a N) (familyWord m)
    (fun p => ContinuousMap.const _ (familyWeight f a p)) U

theorem familySupport_positive (ha : 0 < a) (hf : ∀ i, positiveWindow N a (f i))
    (p : FamilySites N k) (hp : p ∈ familySupport f a N) :
    ∀ q ∈ familyWord m p, (q.1 3).val + 1 < N.val/2 := by
  have h : f p.1 (fun j => position a (p.2 j)) ≠ 0 :=
    right_ne_zero_of_mul ((Finset.mem_filter.mp hp).2)
  intro q hq
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hq
  exact positiveWindow_interior ha (hf p.1) _ h j

include hZ hw in
theorem expectation_pairedFamily :
    expectation β w (pairedFamily (N:=N) Z m f a) =
      ∑ i, ∑ j, reflectedMatrixEntry a β w Z (m j) (f i) (f j)
        (fun x => adjointProduct (opposite N) Z (siteWord x (m i))) := by
  unfold pairedFamily
  rw [expectation_graded_adjoint (opposite N) Z hZ β hw]
  let K (p q : FamilySites N k) := (star (familyWeight f a p) * familyWeight f a q) *
    expectation β w (fun U => fieldProduct Z (familyWord m q) U *
      adjointProduct (opposite N) Z (familyWord m p) U)
  have he : (∑ p ∈ familySupport f a N, ∑ q ∈ familySupport f a N, K p q) =
      ∑ p, ∑ q, K p q := by
    rw [familySupport,Finset.sum_filter]
    refine Finset.sum_congr rfl fun p _ => ?_
    by_cases hp : familyWeight f a p = 0
    · simp [hp,K]
    rw [if_pos hp]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hn => ?_
    have hz : familyWeight f a q = 0 := by_contra fun hv =>
      hn (Finset.mem_filter.mpr ⟨hq,hv⟩)
    simp [K,hz]
  rw [he,Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Fintype.sum_sigma]
  rw [Finset.sum_comm]
  rfl

include hZ hw in
theorem expectation_pairedFamily_spatial
    (ha : 0 < a) (hN : Even N.val) (hf : ∀ i, positiveWindow N a (f i))
    (he : ∀ i j p, star (Z (m i j) p) * adjointFactor p =
      adjointFactor (m i j) * Z (adjointLabel (m i j)) (adjointLabel p))
    (hs : ∀ i j p, Z (m i j) p ≠ 0 → spatialLabel p) :
    expectation β w (pairedFamily (N:=N) Z m f a) =
      ∑ i, ∑ j, (∏ z, adjointFactor (m i z)) *
        latticeCorrelation (N:=N) a β w Z (pairedLabels (m i) (m j)) (pairedTest a (f i) (f j)) := by
  rw [expectation_pairedFamily Z hZ β hw]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    (latticeCorrelation_spatial ha hN (hf i) β w Z (m i) (m j) (f j) hZ (he i) (hs i)).symm

include hw in
theorem expectation_difference {P Q : GaugeField (N*2) → Grassmann N}
    (hp : Tame P) (hq : Tame Q) :
    expectation β w P - expectation β w Q = expectation β w (fun U => P U - Q U) := by
  have he : latticeIntegral β w P - latticeIntegral β w Q =
      latticeIntegral β w (fun U => P U - Q U) := by
    change (∫ U, reading β w P U ∂gaugeMeasure (N*2)) -
      (∫ U, reading β w Q U ∂gaugeMeasure (N*2)) =
        ∫ U, reading β w (fun V => P V - Q V) U ∂gaugeMeasure (N*2)
    rw [← integral_sub (finite hw hp) (finite hw hq)]
    simp only [reading,mul_sub,map_sub]
  rw [expectation,expectation,expectation,← sub_div,he]

theorem tensorPartner_tame {r : ℕ} (x : Fin r → Lattice N) (l : Fin r → Field) :
    Tame (tensorPartner Z x l) :=
  Tame.smul measurable_const ⟨_,fun _ => le_rfl⟩ (column_tame _ _ _)

/- The exact signed error includes every insertion on the reflected half,
   with the physical vacuum denominator and all same-half contractions. -/
include hZ hw in
theorem expectation_pairedFamily_difference
    (ha : 0 < a) (hN : Even N.val) (hf : ∀ i, positiveWindow N a (f i)) :
    expectation β w (pairedFamily (N:=N) Z m f a) -
      (∑ i, ∑ j, (∏ z, adjointFactor (m i z)) *
        latticeCorrelation (N:=N) a β w Z (pairedLabels (m i) (m j)) (pairedTest a (f i) (f j))) =
    ∑ i, ∑ j, reflectedMatrixEntry a β w Z (m j) (f i) (f j)
      (fun x U => adjointProduct (opposite N) Z (siteWord x (m i)) U - tensorPartner Z x (m i) U) := by
  rw [expectation_pairedFamily Z hZ β hw,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [latticeCorrelation_paired ha hN (hf i)]
  simp only [reflectedMatrixEntry,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  let h := fieldProduct_tame Z (siteWord y (m j))
  rw [← mul_sub,expectation_difference β hw
    (h.mul (adjointProduct_tame (opposite N) Z (siteWord x (m i))))
    (h.mul (tensorPartner_tame Z x (m i)))]
  simp only [mul_sub]

include hw in
theorem expectation_pairedFamily_bare
    (ha : 0 < a) (hN : Even N.val) (hf : ∀ i, positiveWindow N a (f i))
    (hs : ∀ i j, spatialLabel (m i j)) :
    expectation β w (pairedFamily (N:=N) 1 m f a) =
      ∑ i, ∑ j, (∏ z, adjointFactor (m i z)) *
        latticeCorrelation (N:=N) a β w 1 (pairedLabels (m i) (m j)) (pairedTest a (f i) (f j)) := by
  have hZ : ∀ m a : Field, ¬ (m.fermionic ↔ a.fermionic) → (1 : Matrix Field Field ℂ) m a = 0 :=
    fun _ _ h => Matrix.one_apply_ne (fun e => h (by rw [e]))
  rw [expectation_pairedFamily 1 hZ β hw]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  symm
  refine latticeCorrelation_adjoint ha hN (hf i) β w 1 (m i) (m j) (f j) fun p x hx U => ?_
  rw [adjointMixedField_one hN x hx U (m i p),mixedField_one,orientedField_spatial _ _ _ (hs i p)]

end
end Paper.Reflection
