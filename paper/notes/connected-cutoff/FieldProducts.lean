import FieldReflection

/-! # Reflection positivity for finite sums of ordered products of target fields

Each site carries the full renormalization matrix of Paper.Target. Its
only algebraic restriction is the parity condition of SuperYangMills.
The products may have different lengths and repeated sites. Their total
parities agree. Continuous scalar coefficients can read all positive
and shared links. Reflection conjugates the coefficients and every row
of the mixing matrix and retains the order of the letters.
-/
namespace Paper.Reflection
open Occupied YM.CF YM.CF.Fock YM.CF.Reflect MeasureTheory
open scoped Matrix.Norms.L2Operator ComplexOrder
attribute [local instance] opCStarAlgebra componentOrder
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (Z : Matrix Field Field ℂ)

def mixedField (x : Lattice N) (U : GaugeField (N*2)) (m : Field) : Grassmann N :=
  ∑ a, Z m a • latticeField x U a

def reflectedMixedField (x : Lattice N) (U : GaugeField (N*2)) (m : Field) : Grassmann N :=
  ∑ a, star (Z m a) • reflectedField cut x U a

theorem mixedField_one (x : Lattice N) (U : GaugeField (N*2)) (m : Field) :
    mixedField 1 x U m = latticeField x U m := by
  simp [mixedField,Matrix.one_apply,ite_smul]

theorem theta_mixedField (x : Lattice N) (U : GaugeField (N*2)) (m : Field) :
    theta (reflectionUnit cut) (rawSource (physicalJ N) (physicalJ_skew N)
      (mixedField Z x (mirrorFineLinks U) m)) =
    rawSource (physicalJ N) (physicalJ_skew N) (reflectedMixedField cut Z x U m) := by
  simp only [mixedField,reflectedMixedField,map_sum,map_smul,theta_sum,theta_smul,
    physical_theta_field]

theorem mixedField_splice (x : Lattice N) (hx : (x 3).val < N.val/2)
    (m : Field) (G X Y : GaugeField (N*2)) :
    mixedField Z x (splice G X Y) m = mixedField Z x (splice G X X) m := by
  unfold mixedField
  exact Finset.sum_congr rfl fun a _ => congrArg (fun v => Z m a • v)
    (latticeField_splice x hx a G X Y)

theorem mixedField_continuous (x : Lattice N) (m : Field) :
    Continuous fun U => rawSource (physicalJ N) (physicalJ_skew N) (mixedField Z x U m) := by
  simp only [mixedField,map_sum,map_smul]
  exact continuous_finsetSum _ fun a _ =>
    (continuous_const (y:=Z m a)).smul (raw_latticeField_continuous x a)

theorem mixedField_sector (hZ : ∀ m a : Field, ¬ (m.fermionic ↔ a.fermionic) → Z m a = 0)
    (x : Lattice N) (hx : (x 3).val < N.val/2) (U : GaugeField (N*2)) (m : Field) :
    Sector (timeSide N) (fieldParity m)
      (rawSource (physicalJ N) (physicalJ_skew N) (mixedField Z x U m)) := by
  rw [mixedField,map_sum]
  apply Sector.sumS
  intro a _
  rw [map_smul]
  by_cases h : fieldParity a = fieldParity m
  · rw [← h]
    exact (raw_latticeField_sector x hx U a).scale _
  · have hd : ¬ (m.fermionic ↔ a.fermionic) := by
      intro he
      apply h
      have ht : fieldParity a = true ↔ fieldParity m = true := by
        rw [fieldParity_iff,fieldParity_iff]
        exact he.symm
      revert ht
      cases fieldParity a <;> cases fieldParity m <;> simp
    rw [hZ m a hd,zero_smul]
    apply Sector.zero

def productParity (v : List (Lattice N × Field)) : Bool :=
  v.foldr (fun p b => Bool.xor (fieldParity p.2) b) false

def fieldProduct (v : List (Lattice N × Field)) (U : GaugeField (N*2)) : Grassmann N :=
  (v.map fun p => mixedField Z p.1 U p.2).prod

def reflectedFieldProduct (v : List (Lattice N × Field)) (U : GaugeField (N*2)) : Grassmann N :=
  (v.map fun p => reflectedMixedField cut Z p.1 U p.2).prod

/-- The ordered insertion in the integrand of Paper.latticeCorrelation. -/
theorem fieldProduct_ofFn {k : ℕ} (x : Fin k → Lattice N) (m : Fin k → Field)
    (U : GaugeField (N*2)) :
    fieldProduct Z (List.ofFn fun j => (x j,m j)) U =
      (List.ofFn fun j => ∑ a, Z (m j) a • latticeField (x j) U a).prod := by
  simp only [fieldProduct,List.map_ofFn,Function.comp_def,mixedField]

theorem theta_fieldProduct (v : List (Lattice N × Field)) (U : GaugeField (N*2)) :
    theta (reflectionUnit cut) (rawSource (physicalJ N) (physicalJ_skew N)
      (fieldProduct Z v (mirrorFineLinks U))) =
    rawSource (physicalJ N) (physicalJ_skew N) (reflectedFieldProduct cut Z v U) := by
  induction v with
  | nil => simp [fieldProduct,reflectedFieldProduct,theta_one]
  | cons p v ih =>
    change theta _ (rawSource _ _ (mixedField Z p.1 (mirrorFineLinks U) p.2 *
      fieldProduct Z v (mirrorFineLinks U))) =
      rawSource _ _ (reflectedMixedField cut Z p.1 U p.2 * reflectedFieldProduct cut Z v U)
    rw [map_mul,map_mul,theta_mul,theta_mixedField,ih]

theorem fieldProduct_continuous (v : List (Lattice N × Field)) :
    Continuous fun U => rawSource (physicalJ N) (physicalJ_skew N) (fieldProduct Z v U) := by
  induction v with
  | nil => exact continuous_const
  | cons p v ih =>
    simp only [fieldProduct,List.map_cons,List.prod_cons,map_mul]
    exact (mixedField_continuous Z p.1 p.2).mul ih

theorem fieldProduct_sector (hZ : ∀ m a : Field, ¬ (m.fermionic ↔ a.fermionic) → Z m a = 0)
    (v : List (Lattice N × Field)) (hv : ∀ p ∈ v, (p.1 3).val < N.val/2)
    (U : GaugeField (N*2)) :
    Sector (timeSide N) (productParity v)
      (rawSource (physicalJ N) (physicalJ_skew N) (fieldProduct Z v U)) := by
  induction v with
  | nil =>
    rw [show fieldProduct Z ([] : List (Lattice N × Field)) U = 1 from rfl,map_one]
    exact Sector.one
  | cons p v ih =>
    rw [show fieldProduct Z (p::v) U =
      mixedField Z p.1 U p.2 * fieldProduct Z v U from rfl,map_mul]
    exact (mixedField_sector Z hZ p.1 (hv p (List.mem_cons_self ..)) U p.2).mul
      (ih (fun q hq => hv q (List.mem_cons_of_mem _ hq)))

theorem fieldProduct_splice (v : List (Lattice N × Field))
    (hv : ∀ p ∈ v, (p.1 3).val < N.val/2) (G X Y : GaugeField (N*2)) :
    fieldProduct Z v (splice G X Y) = fieldProduct Z v (splice G X X) := by
  unfold fieldProduct
  apply congrArg List.prod
  exact List.map_congr_left fun p hp => mixedField_splice Z p.1 (hv p hp) p.2 G X Y

variable {ι : Type*} (s : Finset ι) (l : ι → List (Lattice N × Field))
    (c : ι → C(GaugeField (N*2), ℂ)) (b : Bool)

def fieldSum (U : GaugeField (N*2)) : Grassmann N :=
  ∑ i ∈ s, c i U • fieldProduct Z (l i) U

def reflectedFieldSum (U : GaugeField (N*2)) : Grassmann N :=
  ∑ i ∈ s, star (c i (mirrorFineLinks U)) • reflectedFieldProduct cut Z (l i) U

def fieldProductsPair (U : GaugeField (N*2)) : Grassmann N :=
  chord b • (reflectedFieldSum cut Z s l c U * fieldSum Z s l c U)

theorem theta_fieldSum (U : GaugeField (N*2)) :
    theta (reflectionUnit cut) (rawSource (physicalJ N) (physicalJ_skew N)
      (fieldSum Z s l c (mirrorFineLinks U))) =
    rawSource (physicalJ N) (physicalJ_skew N) (reflectedFieldSum cut Z s l c U) := by
  simp only [fieldSum,reflectedFieldSum,map_sum,map_smul,theta_sum,theta_smul,
    theta_fieldProduct]

theorem fieldSum_continuous :
    Continuous fun U => rawSource (physicalJ N) (physicalJ_skew N) (fieldSum Z s l c U) := by
  simp only [fieldSum,map_sum,map_smul]
  exact continuous_finsetSum _ fun i _ => (c i).continuous.smul (fieldProduct_continuous Z (l i))

theorem fieldProductsPair_raw (U : GaugeField (N*2)) :
    rawSource (physicalJ N) (physicalJ_skew N) (fieldProductsPair cut Z s l c b U) =
      chord b • (theta (reflectionUnit cut) (rawSource (physicalJ N) (physicalJ_skew N)
        (fieldSum Z s l c (mirrorFineLinks U))) *
          rawSource (physicalJ N) (physicalJ_skew N) (fieldSum Z s l c U)) := by
  rw [fieldProductsPair,map_smul,map_mul,theta_fieldSum]

theorem fieldProductsPair_continuous :
    Continuous fun U => rawSource (physicalJ N) (physicalJ_skew N)
      (fieldProductsPair cut Z s l c b U) := by
  simp only [fieldProductsPair_raw]
  have hp := fieldSum_continuous Z s l c
  have hn := (theta_cont (reflectionUnit cut)).comp (hp.comp (mirrorFineLinks_continuous N))
  exact (continuous_const (y:=chord b)).smul (hn.mul hp)

def fieldProductsBox (G : GaugeField (N*2)) : CBox (GaugeField (N*2)) (Component N) :=
  BoundedContinuousFunction.mkOfCompact ⟨fun X =>
    rawSource (physicalJ N) (physicalJ_skew N) (fieldSum Z s l c (splice G X X)),
      (fieldSum_continuous Z s l c).comp
        ((splice_continuous G).comp (continuous_id.prodMk continuous_id))⟩

variable (hZ : ∀ m a : Field, ¬ (m.fermionic ↔ a.fermionic) → Z m a = 0)
    (hs : ∀ i ∈ s, ∀ p ∈ l i, (p.1 3).val < N.val/2)
    (hb : ∀ i ∈ s, productParity (l i) = b)
    (hl : ∀ i ∈ s, ∀ U V : GaugeField (N*2),
      (∀ e ∈ boundaryEdges N ∪ positiveEdges N, U e = V e) → c i U = c i V)

include hZ hs hb in
theorem fieldSum_sector (U : GaugeField (N*2)) :
    Sector (timeSide N) b (rawSource (physicalJ N) (physicalJ_skew N) (fieldSum Z s l c U)) := by
  rw [fieldSum,map_sum]
  apply Sector.sumS
  intro i hi
  rw [map_smul,← hb i hi]
  exact (fieldProduct_sector Z hZ (l i) (hs i hi) U).scale _

include hZ hs hb in
theorem fieldProductsBox_hut (G : GaugeField (N*2)) :
    Hut (timeSide N) b (fieldProductsBox Z s l c G) :=
  fun X => fieldSum_sector Z s l c b hZ hs hb (splice G X X)

include hs hl in
theorem fieldSum_splice (G X Y : GaugeField (N*2)) :
    fieldSum Z s l c (splice G X Y) = fieldSum Z s l c (splice G X X) := by
  unfold fieldSum
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [wordCoefficient_local s c hl i hi G X Y,fieldProduct_splice Z (l i) (hs i hi) G X Y]

include hs hl in
theorem fieldProductsPair_splice (G X Y : GaugeField (N*2)) :
    rawSource (physicalJ N) (physicalJ_skew N)
      (fieldProductsPair cut Z s l c b (splice G X Y)) =
      chord b • (theta (reflectionUnit cut) (fieldProductsBox Z s l c G Y) *
        fieldProductsBox Z s l c G X) := by
  rw [fieldProductsPair_raw,splice_mirror,fieldSum_splice Z s l c hs hl G Y X,
    fieldSum_splice Z s l c hs hl G X Y]
  rfl

variable (hN : Even N.val) (β : ℝ) {w : SU2 → ℝ} (hw : IsCutoff w)
include hZ hs hb hl hN hw

theorem thermal_field_products_nonneg (u : ℝ) (hu : 0 ≤ u) (k : ℕ) :
    0 ≤ ∫ U, (reflectedWeight β w cut u k U : ℂ) *
      thermalReading cut U u (fieldProductsPair cut Z s l c b U) ∂gaugeMeasure (N*2) :=
  thermal_paired_nonneg cut β hw hN (fieldProductsPair cut Z s l c b)
    (fieldProductsPair_continuous cut Z s l c b) (fieldProductsBox Z s l c)
    (fieldProductsBox_hut Z s l c b hZ hs hb) (fieldProductsPair_splice cut Z s l c b hs hl)
    u hu k (physical_crossing_faced cut hN)

theorem transfer_field_products_nonneg :
    0 ≤ transferMoment cut β w (fieldProductsPair cut Z s l c b) :=
  thermal_field_products_nonneg cut Z s l c b hZ hs hb hl hN β hw
    (8 * Real.log (N.val:ℝ)^2) (by positivity) _

theorem heat_field_products_nonneg :
    let u := 8 * Real.log (N.val:ℝ)^2
    let k := ⌈3072 * Real.log (N.val:ℝ)^2⌉₊
    let μ := stripLaw cut u k (weightLaw (wilsonFamily N β hw))
    0 ≤ heatMoment cut μ (fieldProductsPair cut Z s l c b) /
      heatMoment cut μ (fun _ => 1) := by
  dsimp only
  rw [← transferMoment_quotient cut β hw hN]
  exact div_nonneg (transfer_field_products_nonneg cut Z s l c b hZ hs hb hl hN β hw)
    (transferMoment_vacuum cut β hw hN).le

end
end Paper.Reflection

/-! ## Bounded measurability under the original Grassmann pairing -/
namespace Paper.Reflection
open Occupied
attribute [local instance] componentOrder
noncomputable section
variable {N : ℕ+} (cut : Lattice N) (Z : Matrix Field Field ℂ)

private theorem tame_field_scalar {f : GaugeField (N*2) → ℂ} (hf : Continuous f)
    {g : GaugeField (N*2) → Grassmann N} (hg : Tame g) :
    Tame fun U => f U • g U := by
  obtain ⟨C,hC⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact Tame.smul hf.measurable ⟨C,fun U => hC U (Set.mem_univ U)⟩ hg

private theorem continuous_strength (x : Lattice N) (i j : Fin 4) (a : Fin 3) :
    Continuous fun U => fieldStrength U x i j a :=
  (Continuous.matrix_trace (continuous_const.mul
    (continuous_subtype_val.comp (plaquette_continuous (M:=N*2) (fineSite x) i j)))).div_const _

theorem latticeField_tame (x : Lattice N) (m : Field) :
    Tame fun U => latticeField x U m := by
  cases m with
  | bilinear u =>
    simp only [latticeField]
    exact tame_const _
  | strength i j t =>
    simp only [latticeField]
    exact Tame.sum _ (f := fun a U => fieldStrength U x i j a • gluino (x,t,a))
      fun a => tame_field_scalar (continuous_strength x i j a) (tame_const _)

theorem reflectedField_tame (x : Lattice N) (m : Field) :
    Tame fun U => reflectedField cut x U m := by
  cases m with
  | bilinear u => exact latticeField_tame (coarseMirror x) (.bilinear (!u))
  | strength i j t =>
    simp only [reflectedField]
    exact Tame.sum _ (f := fun a U => fieldStrength (mirrorFineLinks U) x i j a •
      reflectedGluino cut (x,t,a)) fun a =>
        tame_field_scalar ((continuous_strength x i j a).comp (mirrorFineLinks_continuous N))
          (tame_const _)

theorem mixedField_tame (x : Lattice N) (m : Field) :
    Tame fun U => mixedField Z x U m :=
  Tame.sum Finset.univ (f := fun a U => Z m a • latticeField x U a) fun a =>
    tame_field_scalar (continuous_const (y:=Z m a)) (latticeField_tame x a)

theorem reflectedMixedField_tame (x : Lattice N) (m : Field) :
    Tame fun U => reflectedMixedField cut Z x U m :=
  Tame.sum Finset.univ (f := fun a U => star (Z m a) • reflectedField cut x U a) fun a =>
    tame_field_scalar (continuous_const (y:=star (Z m a))) (reflectedField_tame cut x a)

theorem fieldProduct_tame (v : List (Lattice N × Field)) : Tame (fieldProduct Z v) := by
  induction v with
  | nil => exact tame_const (1 : Grassmann N)
  | cons p v ih => exact Tame.mul (mixedField_tame Z p.1 p.2) ih

theorem reflectedFieldProduct_tame (v : List (Lattice N × Field)) :
    Tame (reflectedFieldProduct cut Z v) := by
  induction v with
  | nil => exact tame_const (1 : Grassmann N)
  | cons p v ih => exact Tame.mul (reflectedMixedField_tame cut Z p.1 p.2) ih

theorem fieldProductsPair_tame {ι : Type*} (s : Finset ι) (l : ι → List (Lattice N × Field))
    (c : ι → C(GaugeField (N*2), ℂ)) (b : Bool) :
    Tame (fieldProductsPair cut Z s l c b) := by
  have hp : Tame (fieldSum Z s l c) :=
    Tame.sum s (f := fun i U => c i U • fieldProduct Z (l i) U) fun i =>
      tame_field_scalar (c i).continuous (fieldProduct_tame Z (l i))
  have hn : Tame (reflectedFieldSum cut Z s l c) :=
    Tame.sum s (f := fun i U => star (c i (mirrorFineLinks U)) •
      reflectedFieldProduct cut Z (l i) U) fun i =>
        tame_field_scalar ((c i).continuous.comp (mirrorFineLinks_continuous N)).star
          (reflectedFieldProduct_tame cut Z (l i))
  exact tame_field_scalar (continuous_const (y:=YM.CF.Reflect.chord b)) (Tame.mul hn hp)

end
end Paper.Reflection
