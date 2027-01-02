import FieldProducts
import MarkedPolynomial
import TargetCutoff

/-! # The parity blocks of the physical Grassmann expectation

The change of variables λ ↦ −λ has determinant one on the target components.
All crossed terms vanish before gauge integration, even at singular quadratic
forms. Coefficients on the reflected half retain their actual mirrored links.
-/
namespace Paper.Reflection
open YM.CF.Reflect MeasureTheory
open scoped ComplexOrder
noncomputable section
variable {N : ℕ+}

/-- The parity of an observable under the simultaneous sign change of all gluinos. -/
def GrassParity (b : Bool) (O : Grassmann N) : Prop :=
  subst (-1 : FieldOp N) O = if b then -O else O

namespace GrassParity
variable {b d : Bool} {O P : Grassmann N}

theorem one : GrassParity false (1 : Grassmann N) := by simp [GrassParity]

theorem zero : GrassParity b (0 : Grassmann N) := by simp [GrassParity]

theorem scale (h : GrassParity b O) (z : ℂ) : GrassParity b (z • O) := by
  unfold GrassParity at *
  rw [map_smul,h]
  cases b <;> simp

theorem mul (h : GrassParity b O) (k : GrassParity d P) :
    GrassParity (Bool.xor b d) (O * P) := by
  unfold GrassParity at *
  rw [map_mul,h,k]
  cases b <;> cases d <;> simp

theorem sum {ι : Type*} (s : Finset ι) (F : ι → Grassmann N)
    (h : ∀ i ∈ s, GrassParity b (F i)) : GrassParity b (∑ i ∈ s, F i) := by
  unfold GrassParity at *
  rw [map_sum,Finset.sum_congr rfl h]
  cases b <;> simp

theorem berezin_zero (h : GrassParity true O) (K : FieldOp N) :
    berezin (gaussian K * O) = 0 := by
  have e : subst (-1 : FieldOp N) O = -O := h
  have k := ConnectedCutoff.marked_berezin_parity K O
  rw [e,mul_neg,map_neg] at k
  exact CharZero.neg_eq_self_iff.mp k

theorem cross_zero (h : GrassParity b O) (k : GrassParity d P) (hne : b ≠ d)
    (K : FieldOp N) : berezin (gaussian K * (O * P)) = 0 := by
  have t := h.mul k
  have e : Bool.xor b d = true := by cases b <;> cases d <;> simp_all
  rw [e] at t
  exact t.berezin_zero K

end GrassParity

private theorem subst_gluino_neg (p : Component N) :
    subst (-1 : FieldOp N) (gluino p) = -gluino p := by
  change subst (-1 : FieldOp N) (gen p) = -gen p
  rw [subst_gen]
  simp [Matrix.one_apply]

theorem latticeField_parity (x : Lattice N) (U : GaugeField (N*2)) (m : Field) :
    GrassParity (fieldParity m) (latticeField x U m) := by
  cases m with
  | bilinear u =>
    simp only [GrassParity,fieldParity,latticeField,map_sub,map_sum,map_smul,map_mul,
      map_nsmul,map_one,subst_gluino_neg,neg_mul_neg,Bool.false_eq_true,if_false]
  | strength i j s =>
    simp only [GrassParity,fieldParity,latticeField,map_sum,map_smul,subst_gluino_neg,
      smul_neg,Finset.sum_neg_distrib,if_true]

variable (cut : Lattice N) (Z : Matrix Field Field ℂ)

theorem reflectedField_parity (x : Lattice N) (U : GaugeField (N*2)) (m : Field) :
    GrassParity (fieldParity m) (reflectedField cut x U m) := by
  cases m with
  | bilinear u => exact latticeField_parity (coarseMirror x) U (.bilinear (!u))
  | strength i j s =>
    simp only [GrassParity,fieldParity,reflectedField,reflectedGluino,map_sum,map_smul,
      subst_gluino_neg,smul_neg,Finset.sum_neg_distrib,if_true]

variable (hZ : ∀ m a : Field, ¬ (m.fermionic ↔ a.fermionic) → Z m a = 0)

include hZ in
private theorem mixing_zero (m a : Field) (h : fieldParity a ≠ fieldParity m) : Z m a = 0 := by
  apply hZ
  intro he
  apply h
  have ht : fieldParity a = true ↔ fieldParity m = true := by
    rw [fieldParity_iff,fieldParity_iff]
    exact he.symm
  revert ht
  cases fieldParity a <;> cases fieldParity m <;> simp

include hZ in
theorem mixedField_parity (x : Lattice N) (U : GaugeField (N*2)) (m : Field) :
    GrassParity (fieldParity m) (mixedField Z x U m) := by
  unfold mixedField
  refine GrassParity.sum _ _ fun a _ => ?_
  by_cases h : fieldParity a = fieldParity m
  · rw [← h]
    exact (latticeField_parity x U a).scale _
  · rw [mixing_zero Z hZ m a h,zero_smul]
    exact GrassParity.zero

include hZ in
theorem reflectedMixedField_parity (x : Lattice N) (U : GaugeField (N*2)) (m : Field) :
    GrassParity (fieldParity m) (reflectedMixedField cut Z x U m) := by
  unfold reflectedMixedField
  refine GrassParity.sum _ _ fun a _ => ?_
  by_cases h : fieldParity a = fieldParity m
  · rw [← h]
    exact (reflectedField_parity cut x U a).scale _
  · rw [mixing_zero Z hZ m a h,star_zero,zero_smul]
    exact GrassParity.zero

include hZ in
theorem fieldProduct_parity (v : List (Lattice N × Field)) (U : GaugeField (N*2)) :
    GrassParity (productParity v) (fieldProduct Z v U) := by
  induction v with
  | nil => exact GrassParity.one
  | cons p v ih => exact (mixedField_parity Z hZ p.1 U p.2).mul ih

include hZ in
theorem reflectedFieldProduct_parity (v : List (Lattice N × Field)) (U : GaugeField (N*2)) :
    GrassParity (productParity v) (reflectedFieldProduct cut Z v U) := by
  induction v with
  | nil => exact GrassParity.one
  | cons p v ih => exact (reflectedMixedField_parity cut Z hZ p.1 U p.2).mul ih

variable (β : ℝ) (w : SU2 → ℝ)

/-- No measurability or regularity assumption on the weight is needed for vanishing. -/
theorem expectation_cross_zero {b d : Bool} {O P : GaugeField (N*2) → Grassmann N}
    (h : ∀ U, GrassParity b (O U)) (k : ∀ U, GrassParity d (P U)) (hne : b ≠ d) :
    expectation β w (fun U => O U * P U) = 0 := by
  have he (U : GaugeField (N*2)) (K : FieldOp N) :
      berezin (gaussian K * (O U * P U)) = 0 := (h U).cross_zero (k U) hne K
  simp only [expectation,latticeIntegral,he,mul_zero,integral_zero,zero_div]

include hZ in
theorem fieldProduct_cross_zero (v u : List (Lattice N × Field))
    (hne : productParity v ≠ productParity u) :
    expectation β w (fun U => reflectedFieldProduct cut Z v U * fieldProduct Z u U) = 0 :=
  expectation_cross_zero β w (reflectedFieldProduct_parity cut Z hZ v)
    (fieldProduct_parity Z hZ u) hne

variable {ι : Type*} (s : Finset ι) (l : ι → List (Lattice N × Field))
    (c : ι → C(GaugeField (N*2), ℂ))

include hZ in
theorem fieldSum_parity {b : Bool} (h : ∀ i ∈ s, productParity (l i) = b)
    (U : GaugeField (N*2)) : GrassParity b (fieldSum Z s l c U) := by
  unfold fieldSum
  refine GrassParity.sum _ _ fun i hi => ?_
  rw [← h i hi]
  exact (fieldProduct_parity Z hZ (l i) U).scale _

include hZ in
theorem reflectedFieldSum_parity {b : Bool} (h : ∀ i ∈ s, productParity (l i) = b)
    (U : GaugeField (N*2)) : GrassParity b (reflectedFieldSum cut Z s l c U) := by
  unfold reflectedFieldSum
  refine GrassParity.sum _ _ fun i hi => ?_
  rw [← h i hi]
  exact (reflectedFieldProduct_parity cut Z hZ (l i) U).scale _

include hZ in
theorem fieldSum_cross_zero {κ : Type*} (t : Finset κ) (l' : κ → List (Lattice N × Field))
    (c' : κ → C(GaugeField (N*2), ℂ)) {b d : Bool}
    (hb : ∀ i ∈ s, productParity (l i) = b) (hd : ∀ j ∈ t, productParity (l' j) = d)
    (hne : b ≠ d) (z : GaugeField (N*2) → ℂ) :
    expectation β w (fun U =>
      (z U • reflectedFieldSum cut Z s l c U) * fieldSum Z t l' c' U) = 0 :=
  expectation_cross_zero β w (fun U => (reflectedFieldSum_parity cut Z hZ s l c hb U).scale (z U))
    (fieldSum_parity Z hZ t l' c' hd) hne

/-- Partition the original index set by total fermion parity. -/
def parityBlock (b : Bool) : Finset ι := s.filter fun i => productParity (l i) = b

theorem parityBlock_mem {b : Bool} {i : ι} :
    i ∈ parityBlock s l b ↔ i ∈ s ∧ productParity (l i) = b := Finset.mem_filter

private theorem parity_split (F : ι → Grassmann N) :
    (∑ i ∈ s, F i) =
      (∑ i ∈ parityBlock s l false, F i) + ∑ i ∈ parityBlock s l true, F i := by
  simpa [parityBlock] using
    (Finset.sum_filter_add_sum_filter_not s (fun i => productParity (l i) = false) F).symm

/-- The full test with the twist on each reflected monomial and all four
products present, including the two off-diagonal blocks. -/
def gradedFieldProductsPair (U : GaugeField (N*2)) : Grassmann N :=
  (∑ i ∈ s, chord (productParity (l i)) •
    (star (c i (mirrorFineLinks U)) • reflectedFieldProduct cut Z (l i) U)) *
      fieldSum Z s l c U

theorem gradedFieldProductsPair_tame : Tame (gradedFieldProductsPair cut Z s l c) := by
  have hp : Tame (fieldSum Z s l c) := by
    refine Tame.sum s (f := fun i U => c i U • fieldProduct Z (l i) U) fun i => ?_
    obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn (c i).continuous.continuousOn
    exact Tame.smul (c i).continuous.measurable ⟨C,fun U => hC U (Set.mem_univ U)⟩
      (fieldProduct_tame Z (l i))
  refine Tame.mul (Tame.sum s (f := fun i U => chord (productParity (l i)) •
    (star (c i (mirrorFineLinks U)) • reflectedFieldProduct cut Z (l i) U))
      (fun i => ?_)) hp
  have hc := ((c i).continuous.comp (mirrorFineLinks_continuous N)).star
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  exact Tame.smul (c := fun _ : GaugeField (N*2) => chord (productParity (l i)))
    measurable_const ⟨_,fun _ => le_rfl⟩
    (Tame.smul hc.measurable ⟨C,fun U => hC U (Set.mem_univ U)⟩
      (reflectedFieldProduct_tame cut Z (l i)))

theorem gradedFieldProductsPair_split (U : GaugeField (N*2)) :
    gradedFieldProductsPair cut Z s l c U =
      (chord false • reflectedFieldSum cut Z (parityBlock s l false) l c U +
       chord true • reflectedFieldSum cut Z (parityBlock s l true) l c U) *
      (fieldSum Z (parityBlock s l false) l c U + fieldSum Z (parityBlock s l true) l c U) := by
  have he (b : Bool) :
      (∑ i ∈ parityBlock s l b, chord (productParity (l i)) •
        (star (c i (mirrorFineLinks U)) • reflectedFieldProduct cut Z (l i) U)) =
        chord b • reflectedFieldSum cut Z (parityBlock s l b) l c U := by
    rw [reflectedFieldSum,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [((parityBlock_mem s l).mp hi).2]
  rw [gradedFieldProductsPair,parity_split s l,he,he]
  exact congrArg (_ * ·) (parity_split s l fun i => c i U • fieldProduct Z (l i) U)

private theorem graded_berezin {A B C D : Grassmann N} (hA : GrassParity false A)
    (hB : GrassParity true B) (hC : GrassParity false C) (hD : GrassParity true D)
    (K : FieldOp N) :
    berezin (gaussian K * ((chord false • A + chord true • B) * (C + D))) =
      berezin (gaussian K * (chord false • (A * C))) +
      berezin (gaussian K * (chord true • (B * D))) := by
  have hAD := (hA.scale (chord false)).cross_zero hD (by decide) K
  have hBC := (hB.scale (chord true)).cross_zero hC (by decide) K
  rw [← smul_mul_assoc,← smul_mul_assoc]
  simp only [add_mul,mul_add,map_add,hAD,hBC,add_zero,zero_add]

include hZ in
theorem gradedFieldProductsPair_berezin (U : GaugeField (N*2)) (K : FieldOp N) :
    berezin (gaussian K * gradedFieldProductsPair cut Z s l c U) =
      berezin (gaussian K * fieldProductsPair cut Z (parityBlock s l false) l c false U) +
      berezin (gaussian K * fieldProductsPair cut Z (parityBlock s l true) l c true U) := by
  have hb (b : Bool) : ∀ i ∈ parityBlock s l b, productParity (l i) = b :=
    fun _ hi => ((parityBlock_mem s l).mp hi).2
  rw [gradedFieldProductsPair_split]
  exact graded_berezin
    (reflectedFieldSum_parity cut Z hZ _ l c (hb false) U)
    (reflectedFieldSum_parity cut Z hZ _ l c (hb true) U)
    (fieldSum_parity Z hZ _ l c (hb false) U)
    (fieldSum_parity Z hZ _ l c (hb true) U) K

include hZ in
/-- Only the two diagonal terms need integrability. The identity before
integration holds for every quadratic form and every gauge configuration. -/
theorem gradedFieldProductsPair_expectation (hw : IsCutoff w) :
    expectation β w (gradedFieldProductsPair cut Z s l c) =
      expectation β w (fieldProductsPair cut Z (parityBlock s l false) l c false) +
      expectation β w (fieldProductsPair cut Z (parityBlock s l true) l c true) := by
  let F (b : Bool) := fieldProductsPair cut Z (parityBlock s l b) l c b
  have hF (b : Bool) : Integrable (ConnectedCutoff.reading β w (F b)) (gaugeMeasure (N*2)) :=
    ConnectedCutoff.finite hw (fieldProductsPair_tame cut Z _ l c b)
  have e : ConnectedCutoff.reading β w (gradedFieldProductsPair cut Z s l c) =
      fun U => ConnectedCutoff.reading β w (F false) U + ConnectedCutoff.reading β w (F true) U := by
    funext U
    simp only [ConnectedCutoff.reading,F,gradedFieldProductsPair_berezin cut Z hZ s l c U,mul_add]
  have hI : latticeIntegral β w (gradedFieldProductsPair cut Z s l c) =
      latticeIntegral β w (F false) + latticeIntegral β w (F true) := by
    change (∫ U, ConnectedCutoff.reading β w (gradedFieldProductsPair cut Z s l c) U
      ∂gaugeMeasure (N*2)) = _
    rw [e]
    exact integral_add (hF false) (hF true)
  unfold expectation
  rw [hI,add_div]

end
end Paper.Reflection
