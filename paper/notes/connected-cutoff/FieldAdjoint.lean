import FieldProducts
import Retuned

/-! # Reversing the reflected word in the original massless expectation

The phase in the Fock cone is applied once per parity sector. Moving
the positive word to the left and reversing its reflected partner turns
that phase into a factor of -i for each fermionic reflected letter.
The calculation is in the exterior algebra, before the Berezin integral.
-/
namespace Paper.Reflection
open Occupied YM.CF.Reflect ConnectedCutoff MeasureTheory
noncomputable section
variable {N : ℕ+}

private inductive Grade : Bool → Grassmann N → Prop
  | zero (b : Bool) : Grade b 0
  | one : Grade false 1
  | glu (p : Component N) : Grade true (gluino p)
  | add {b x y} : Grade b x → Grade b y → Grade b (x+y)
  | scale {b x} (z : ℂ) : Grade b x → Grade b (z • x)
  | mul {b d x y} : Grade b x → Grade d y → Grade (b ^^ d) (x*y)

private def paritySign (b d : Bool) : ℂ := if b && d then -1 else 1

private theorem Grade.sum {ι : Type*} (s : Finset ι) {b : Bool} {f : ι → Grassmann N}
    (h : ∀ i, Grade b (f i)) : Grade b (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty]; exact Grade.zero _
  | insert i s hi ih => rw [Finset.sum_insert hi]; exact (h i).add ih

private theorem Grade.glu_swap {b : Bool} {X : Grassmann N} (hx : Grade b X)
    (p : Component N) :
    gluino p * X = paritySign true b • (X * gluino p) := by
  induction hx with
  | zero => simp
  | one => simp [paritySign]
  | glu q => simp [paritySign]; exact gen_swap p q
  | add _ _ h k => rw [mul_add,h,k,add_mul,smul_add]
  | scale z _ h => rw [mul_smul_comm,h,smul_mul_assoc,smul_comm z]
  | @mul b d x y _ _ h k =>
    rw [← mul_assoc,h,smul_mul_assoc,mul_assoc,k,mul_smul_comm,smul_smul,← mul_assoc]
    have e : paritySign true b * paritySign true d = paritySign true (b ^^ d) := by
      cases b <;> cases d <;> simp [paritySign]
    rw [e]

private theorem Grade.swap {b d : Bool} {X Y : Grassmann N}
    (hx : Grade b X) (hy : Grade d Y) :
    X * Y = paritySign b d • (Y * X) := by
  induction hx with
  | zero => simp
  | one => simp [paritySign]
  | glu p => exact hy.glu_swap p
  | add _ _ h k => rw [add_mul,h,k,mul_add,smul_add]
  | scale z _ h => rw [smul_mul_assoc,h,mul_smul_comm,smul_comm z]
  | @mul b c x y _ _ h k =>
    rw [mul_assoc,k,mul_smul_comm,← mul_assoc,h,smul_mul_assoc,smul_smul,mul_assoc]
    have e : paritySign c d * paritySign b d = paritySign (b ^^ c) d := by
      cases b <;> cases c <;> cases d <;> simp [paritySign]
    rw [e]

private theorem lattice_grade (x : Lattice N) (U : GaugeField (N*2)) (m : Field) :
    Grade (fieldParity m) (latticeField x U m) := by
  cases m with
  | bilinear u =>
    rw [latticeField,sub_eq_add_neg,← Nat.cast_smul_eq_nsmul ℂ,← neg_smul]
    refine Grade.add ?_ (Grade.one.scale _)
    refine Grade.sum _ fun s => Grade.sum _ fun t => Grade.sum _ fun a => ?_
    exact ((Grade.glu (x,s,a)).mul (Grade.glu (x,t,a))).scale _
  | strength i j s =>
    rw [latticeField]
    exact Grade.sum _ fun a => (Grade.glu (x,s,a)).scale _

private theorem reflected_grade (cut x : Lattice N) (U : GaugeField (N*2)) (m : Field) :
    Grade (fieldParity m) (reflectedField cut x U m) := by
  cases m with
  | bilinear u => exact lattice_grade (coarseMirror x) U (.bilinear (!u))
  | strength i j s =>
    rw [reflectedField]
    refine Grade.sum _ fun a => ?_
    rw [reflectedGluino_apply]
    exact ((Grade.glu _).scale _).scale _

variable (cut : Lattice N) (Z : Matrix Field Field ℂ)
variable (hZ : ∀ m a : Field, ¬ (m.fermionic ↔ a.fermionic) → Z m a = 0)

private theorem mixed_grade (f : Field → Grassmann N) (hf : ∀ a, Grade (fieldParity a) (f a))
    (m : Field) (z : Field → ℂ) (hz : ∀ a, ¬ (m.fermionic ↔ a.fermionic) → z a = 0) :
    Grade (fieldParity m) (∑ a, z a • f a) := by
  refine Grade.sum _ fun a => ?_
  by_cases h : m.fermionic ↔ a.fermionic
  · have he : fieldParity m = fieldParity a := by
      rw [← fieldParity_iff,← fieldParity_iff] at h
      exact Bool.eq_iff_iff.mpr h
    rw [he]
    exact (hf a).scale _
  · rw [hz a h,zero_smul]
    exact Grade.zero _

include hZ in
private theorem product_grade (U : GaugeField (N*2)) (v : List (Lattice N × Field)) :
    Grade (productParity v) (fieldProduct Z v U) := by
  induction v with
  | nil => exact Grade.one
  | cons p v ih =>
    exact (mixed_grade (latticeField p.1 U) (lattice_grade p.1 U) p.2 (Z p.2)
      (hZ p.2)).mul ih

include hZ in
private theorem reflected_mixed_grade (U : GaugeField (N*2)) (p : Lattice N × Field) :
    Grade (fieldParity p.2) (reflectedMixedField cut Z p.1 U p.2) :=
  mixed_grade (reflectedField cut p.1 U) (reflected_grade cut p.1 U) p.2
    (fun a => star (Z p.2 a)) (fun a h => by rw [hZ p.2 a h,star_zero])

include hZ in
private theorem reflected_product_grade (U : GaugeField (N*2)) (v : List (Lattice N × Field)) :
    Grade (productParity v) (reflectedFieldProduct cut Z v U) := by
  induction v with
  | nil => exact Grade.one
  | cons p v ih => exact (reflected_mixed_grade cut Z hZ U p).mul ih

def adjointMixedField (x : Lattice N) (U : GaugeField (N*2)) (m : Field) : Grassmann N :=
  (if fieldParity m then -Complex.I else 1) • reflectedMixedField cut Z x U m

def adjointProduct (v : List (Lattice N × Field)) (U : GaugeField (N*2)) : Grassmann N :=
  (v.reverse.map fun p => adjointMixedField cut Z p.1 U p.2).prod

private def turnPhase (p q : Bool) : ℂ :=
  if p then (if q then Complex.I else -Complex.I) else 1

private theorem turn_step (p q b : Bool) :
    turnPhase (p ^^ q) b * paritySign p (q ^^ b) =
      turnPhase q b * (if p then -Complex.I else 1) := by
  cases p <;> cases q <;> cases b <;> simp [turnPhase,paritySign]

include hZ in
private theorem turn_product (v : List (Lattice N × Field)) (U : GaugeField (N*2))
    {b : Bool} {A : Grassmann N} (hA : Grade b A) :
    turnPhase (productParity v) b • (reflectedFieldProduct cut Z v U * A) =
      A * adjointProduct cut Z v U := by
  induction v with
  | nil => simp [productParity,turnPhase,reflectedFieldProduct,adjointProduct]
  | cons p v ih =>
    have he : adjointProduct cut Z (p::v) U =
        adjointProduct cut Z v U * adjointMixedField cut Z p.1 U p.2 := by
      simp [adjointProduct]
    rw [he,← mul_assoc,← ih,adjointMixedField,smul_mul_assoc,mul_smul_comm,smul_smul]
    change turnPhase (fieldParity p.2 ^^ productParity v) b •
      ((reflectedMixedField cut Z p.1 U p.2 * reflectedFieldProduct cut Z v U) * A) = _
    rw [mul_assoc,(reflected_mixed_grade cut Z hZ U p).swap
      ((reflected_product_grade cut Z hZ U v).mul hA),smul_smul,turn_step]

include hZ in
theorem fieldProducts_adjoint (v w : List (Lattice N × Field)) (U : GaugeField (N*2))
    (h : productParity v = productParity w) :
    chord (productParity v) • (reflectedFieldProduct cut Z v U * fieldProduct Z w U) =
      fieldProduct Z w U * adjointProduct cut Z v U := by
  have he : turnPhase (productParity v) (productParity w) = chord (productParity v) := by
    rw [← h]
    cases productParity v <;> rfl
  rw [← he]
  exact turn_product cut Z hZ v U (product_grade Z hZ U w)


variable {ι : Type*} (s : Finset ι) (l : ι → List (Lattice N × Field))
    (c : ι → C(GaugeField (N*2), ℂ)) (b : Bool)

include hZ in
theorem fieldProductsPair_adjoint (hb : ∀ i ∈ s, productParity (l i) = b)
    (U : GaugeField (N*2)) :
    fieldProductsPair cut Z s l c b U =
      ∑ i ∈ s, ∑ j ∈ s, (star (c i (mirrorFineLinks U)) * c j U) •
        (fieldProduct Z (l j) U * adjointProduct cut Z (l i) U) := by
  simp only [fieldProductsPair,reflectedFieldSum,fieldSum,Finset.sum_mul,Finset.mul_sum,
    smul_mul_smul_comm, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_
  rw [smul_comm (chord b),← hb i hi,fieldProducts_adjoint cut Z hZ _ _ U
    ((hb i hi).trans (hb j hj).symm)]

theorem adjointProduct_tame (v : List (Lattice N × Field)) :
    Tame (adjointProduct cut Z v) := by
  induction v with
  | nil => exact tame_const (1 : Grassmann N)
  | cons p v ih =>
    have he : adjointProduct cut Z (p::v) = fun U =>
        adjointProduct cut Z v U * adjointMixedField cut Z p.1 U p.2 := by
      funext U
      simp [adjointProduct]
    rw [he]
    exact ih.mul (Tame.smul measurable_const ⟨_,fun _ => le_rfl⟩
      (reflectedMixedField_tame cut Z p.1 p.2))

theorem expectation_finite_sum {w : SU2 → ℝ} (β : ℝ) (hw : IsCutoff w)
    (F : ι → GaugeField (N*2) → Grassmann N) (hF : ∀ i, Tame (F i)) :
    expectation β w (fun U => ∑ i ∈ s, F i U) = ∑ i ∈ s, expectation β w (F i) := by
  simp only [expectation,← Finset.sum_div]
  apply congrArg (· / _)
  change (∫ U, reading β w (fun V => ∑ i ∈ s, F i V) U ∂gaugeMeasure (N*2)) =
    ∑ i ∈ s, ∫ U, reading β w (F i) U ∂gaugeMeasure (N*2)
  rw [← integral_finsetSum _ (fun i _ => finite hw (hF i))]
  simp only [ConnectedCutoff.reading,Finset.mul_sum,map_sum]

theorem expectation_scalar (β : ℝ) (w : SU2 → ℝ) (z : ℂ)
    (F : GaugeField (N*2) → Grassmann N) :
    expectation β w (fun U => z • F U) = z * expectation β w F := by
  simp only [expectation,latticeIntegral,mul_smul_comm,map_smul,smul_eq_mul]
  rw [← mul_div_assoc,← integral_const_mul]
  apply congrArg (· / _)
  exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _)

include hZ in
theorem expectation_fieldProductsPair (hb : ∀ i ∈ s, productParity (l i) = b)
    (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w) (d : ι → ℂ) :
    expectation β w (fieldProductsPair cut Z s l (fun i => ContinuousMap.const _ (d i)) b) =
      ∑ i ∈ s, ∑ j ∈ s, (star (d i) * d j) *
        expectation β w (fun U => fieldProduct Z (l j) U * adjointProduct cut Z (l i) U) := by
  let F (i j : ι) (U : GaugeField (N*2)) :=
    (star (d i) * d j) • (fieldProduct Z (l j) U * adjointProduct cut Z (l i) U)
  have ht (i j : ι) : Tame (F i j) :=
    Tame.smul measurable_const ⟨_,fun _ => le_rfl⟩
      ((fieldProduct_tame Z (l j)).mul (adjointProduct_tame cut Z (l i)))
  rw [funext (fieldProductsPair_adjoint cut Z hZ s l _ b hb)]
  change expectation β w (fun U => ∑ i ∈ s, ∑ j ∈ s, F i j U) = _
  rw [expectation_finite_sum s β hw (fun i U => ∑ j ∈ s, F i j U)
      (fun i => Tame.sum s (ht i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [expectation_finite_sum s β hw (F i) (ht i)]
  exact Finset.sum_congr rfl fun j _ => expectation_scalar β w _ _

end
end Paper.Reflection
