import WeylMaximum.Integral

/-! The estimate is homogeneous in the two rows. Every spectral projection preserves both support and chirality on gauge support. -/
namespace XuGap.WeylMaximum
noncomputable section
open scoped BigOperators

section
open Matrix ActualFiniteSU2OverlapU01 ActualU2AdmittedSkew ActualU2GWAlgebra ActualU2GaugeMass
open MeasureTheory
open OrderedBound (length)
open ModeProduct (spectrum frame)
open TwoCofactor (ratio opposite)
open SpectralWindows (splitAt)
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (t : ℝ) (f g v : Slot n → ℂ)
local notation "D" => overlap U
local notation "L" => star (overlap U) * overlap U
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "Γ" => chir (n:=n)
local notation "W" => fieldWord U masslessTuning 2
local notation "G" => gaugeDensity β U
local notation "B" => TwoCofactor.opposite U
local notation "P" => PairedCells.cell U (SpectralWindows.splitAt t) true
variable (b : Fin 2 → ℝ)
local notation "t₀" => min (b 0) (b 1)
local notation "Y" => Fin 2 → Slot n → ℂ
local notation "x" => least U
local notation "r" => Real.sqrt (TwoCofactor.ratio (least U))
local notation "Z" => ModeProduct.density β U 0
local notation "M" => ModeProduct.density β U 2

include lo even in
theorem product (F : Y) (s : ∀ i, F i ᵥ* project b U i = F i) :
    ‖(G : ℂ) * W F‖ ≤ density β U b * ∏ i, length (F i) := by
  obtain ⟨p,q,h⟩ := (fixed U b F).mp s
  by_cases y : Real.sqrt x ≤ t₀
  · rw [density,if_pos y,Fin.prod_univ_two]
    by_cases e : G = 0
    · simp [e,ModeProduct.density]
    have w := value β U e lo even (F 0) (F 1) q h
    rw [show ![F 0,F 1] = F by funext i; fin_cases i <;> rfl] at w
    rw [w,norm_mul,Complex.norm_of_nonneg (ModeProduct.nonnegative_density _ _ _)]
    rcases (interval U).1.eq_or_lt with u|u
    · rw [singular β U u.symm,zero_mul,zero_mul,zero_mul]
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((dual _ _).trans ?_)
      (ModeProduct.nonnegative_density _ _ _)
    rw [mul_left_comm r]
    exact mul_le_mul_of_nonneg_left ((OrderedBound.right (F 1) B).trans
      (mul_le_mul_of_nonneg_right (norm_bound β U u e) (OrderedBound.positive _)))
      (OrderedBound.positive _)
  rw [density,if_neg y,outside U b (lt_of_not_ge y) F p,mul_zero,norm_zero,zero_mul]

variable {ι : Type} [DecidableEq ι] (κ : ℝ → ι) (c : ι)
open PairedCells (cell)

theorem commute (i : Fin 2) :
    cell U κ c * NestedWindows.project b U i = NestedWindows.project b U i * cell U κ c := by
  rw [NestedWindows.project,PairedCells.diagonal,PairedCells.diagonal,
    PowerTrace.mul,PowerTrace.mul]
  exact congrArg (PowerTrace.along _) (funext fun _ => mul_comm _ _)

include z in
theorem preserve (F : Y) (s : ∀ i, F i ᵥ* project b U i = F i) (j : Fin 2 → ι) :
    ∀ i, (F i ᵥ* cell U κ (j i)) ᵥ* project b U i = F i ᵥ* cell U κ (j i) := by
  obtain ⟨p,q,h⟩ := (fixed U b F).mp s
  have e (l : ι) : Γ * cell U κ l = cell U κ l * Γ := TwoCofactor.functions β U z _
  apply (fixed U b (fun i => F i ᵥ* cell U κ (j i))).mpr
  refine ⟨fun i => ?_,?_,?_⟩
  · rw [vecMul_vecMul,commute,← vecMul_vecMul,p]
  · rw [vecMul_vecMul,← e,← vecMul_vecMul,q]
  rw [vecMul_vecMul,← e,← vecMul_vecMul,h,neg_vecMul]

end

/-! Resolve both rows independently. Parseval and the parity selection rule give the same sharp bound for the full variation. -/
section
open Matrix ActualFiniteSU2OverlapU01 ActualU2AdmittedSkew ActualU2GWAlgebra ActualU2GaugeMass
open MeasureTheory
open OrderedBound (length)
open ModeProduct (spectrum frame)
open TwoCofactor (ratio opposite)
open SpectralWindows (splitAt)
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (t : ℝ) (f g v : Slot n → ℂ)
local notation "D" => overlap U
local notation "L" => star (overlap U) * overlap U
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "Γ" => chir (n:=n)
local notation "W" => fieldWord U masslessTuning 2
local notation "G" => gaugeDensity β U
local notation "B" => TwoCofactor.opposite U
local notation "P" => PairedCells.cell U (SpectralWindows.splitAt t) true
variable (b : Fin 2 → ℝ)
local notation "t₀" => min (b 0) (b 1)
local notation "Y" => Fin 2 → Slot n → ℂ
local notation "x" => least U
local notation "r" => Real.sqrt (TwoCofactor.ratio (least U))
local notation "Z" => ModeProduct.density β U 0
local notation "M" => ModeProduct.density β U 2
variable (F : Config n → Fin 2 → Slot n → ℂ)
local notation "H" => SharpVariation.sharp U β F

include lo even
open PairedCells (cell)

theorem partition {ι : Type} [DecidableEq ι] [Fintype ι] (κ : ℝ → ι)
    (s : ∀ i, F U i ᵥ* project b U i = F U i) :
    CellMeasure.variation β U κ F ≤ density β U b * ∏ i, length (F U i) := by
  by_cases e : G = 0
  · rw [CellMeasure.factor,e,zero_mul]
    exact mul_nonneg (nonnegative β U b) (Finset.prod_nonneg fun _ _ => OrderedBound.positive _)
  let w (i : Fin 2) (c : ι) := length (F U i ᵥ* cell U κ c)
  have t := PairedCells.estimate w (fun _ _ => OrderedBound.positive _)
    (fun i => length (F U i)) (fun _ => (PairedCells.euclidean U κ _).le)
    _ (nonnegative β U b) (CellMeasure.source β U κ F)
    (fun j h => PairedCells.selection β U e even κ (F U) j (right_ne_zero_of_mul h))
    (fun j => product β U lo even b _ (preserve β U e b κ (F U) s j))
  simpa only [CellMeasure.variation,PairedCells.count,Nat.cast_zero,zero_add,one_mul] using t

theorem variation (s : ∀ i, F U i ᵥ* project b U i = F U i) :
    H ≤ density β U b * ∏ i, length (F U i) := by
  rw [SharpVariation.greatest U β F _ (HeightLabels.resolutionAt U)]
  exact partition β U lo even b F _ s

end

/-! The physical two gluino insertions supply exactly one power of the spacing even after taking absolute values at distinct ordered height assignments. -/
section
open Matrix ActualFiniteSU2OverlapU01 ActualU2AdmittedSkew ActualU2GWAlgebra ActualU2GaugeMass
open MeasureTheory
open OrderedBound (length)
open ModeProduct (spectrum frame)
open TwoCofactor (ratio opposite)
open SpectralWindows (splitAt)
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (t : ℝ) (f g v : Slot n → ℂ)
local notation "D" => overlap U
local notation "L" => star (overlap U) * overlap U
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "Γ" => chir (n:=n)
local notation "W" => fieldWord U masslessTuning 2
local notation "G" => gaugeDensity β U
local notation "B" => TwoCofactor.opposite U
local notation "P" => PairedCells.cell U (SpectralWindows.splitAt t) true
variable (b : Fin 2 → ℝ)
local notation "t₀" => min (b 0) (b 1)
local notation "Y" => Fin 2 → Slot n → ℂ
local notation "x" => least U
local notation "r" => Real.sqrt (TwoCofactor.ratio (least U))
local notation "Z" => ModeProduct.density β U 0
local notation "M" => ModeProduct.density β U 2
variable (F : Config n → Fin 2 → Slot n → ℂ)
local notation "H" => SharpVariation.sharp U β F
variable (a : ℝ) (ha : 0 < a) (hβ : 0 ≤ β) (E : Set (Config n))
    (hF : MeasurableMaximum.tests a (project b) F)
local notation "Q" => fun (A : Config n) (i : Fin 2) => smearedGluinoRow a (F A i)
local notation "law" => linkMeasure n
local notation "base" => Complex.re (denominator (n:=n) β masslessTuning)
local notation "V" => fun (A : Config n) => SharpVariation.sharp A β Q

include lo even ha hF

theorem resolved : V U ≤ a * density β U b := by
  have y (i : Fin 2) : smearedGluinoRow a (F U i) = (((a^2 * Real.sqrt a):ℝ):ℂ) • F U i := rfl
  have h (i : Fin 2) : length (Q U i) ≤ Real.sqrt a := by
    change length (fun j => (((a^2 * Real.sqrt a):ℝ):ℂ) * F U i j) ≤ _
    rw [OrderedBound.scalar,Complex.norm_of_nonneg (by positivity),
      mul_comm (a^2),mul_assoc]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg _) ((hF.2 U).1 i)
  have t := variation β U lo even b Q fun i => by
    rw [y,smul_vecMul,(hF.2 U).2]
  refine t.trans ?_
  rw [mul_comm a]
  refine mul_le_mul_of_nonneg_left ?_ (nonnegative β U b)
  have e := Finset.prod_le_prod (s:=Finset.univ) (fun i _ => OrderedBound.positive (Q U i))
    (fun i _ => h i)
  rwa [Finset.prod_const,Finset.card_univ,Fintype.card_fin,Real.sq_sqrt ha.le] at e

theorem summable : Integrable V law := by
  have m (i : Fin 2) (j : Slot n) : Measurable (fun A => Q A i j) :=
    measurable_const.mul ((hF.1 i).1 j)
  refine ((integrable β lo even b).const_mul a).mono' (SharpVariation.borel β Q m).aestronglyMeasurable
    (Filter.Eventually.of_forall fun A => ?_)
  rw [Real.norm_of_nonneg (SharpVariation.nonnegative _ _ _)]
  exact resolved β A lo even b F a ha hF

omit lo even ha hF in
theorem lower_bound : ‖MeasurableMaximum.integrand β a F U‖ ≤ V U := by
  have t := HeightLabels.value_le U β Q (fun _ _ => 1)
  rwa [HeightLabels.unit,HeightLabels.unit_mass] at t

def absolute := (∫ A in E, V A ∂law) / base

include hβ in
theorem sandwich :
    MeasurableMaximum.variation β a F E ≤ absolute β F a E ∧
    absolute β F a E ≤ a * (∫ A in E, density β A b ∂law) / base := by
  have y := (summable β lo even b F a ha hF).integrableOn (s:=E)
  have h := (BareBound.zero_mass (n:=n) β lo even).le
  constructor
  · exact div_le_div_of_nonneg_right (integral_mono
      (MeasurableMaximum.integrable β lo even a ha hβ (project b) F hF).norm.integrableOn
      y (fun A => lower_bound β A F a)) h
  rw [← integral_const_mul]
  exact div_le_div_of_nonneg_right (integral_mono y
    ((integrable β lo even b).const_mul a).integrableOn
    (fun A => resolved β A lo even b F a ha hF)) h

end

/-! The same test family realizes the maximum signed modulus and the maximum total absolute variation over independent heights. -/
section
open Matrix ActualFiniteSU2OverlapU01 ActualU2AdmittedSkew ActualU2GWAlgebra ActualU2GaugeMass
open MeasureTheory
open OrderedBound (length)
open ModeProduct (spectrum frame)
open TwoCofactor (ratio opposite)
open SpectralWindows (splitAt)
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (t : ℝ) (f g v : Slot n → ℂ)
local notation "D" => overlap U
local notation "L" => star (overlap U) * overlap U
local notation "d" => ModeProduct.spectrum (overlap U)
local notation "Γ" => chir (n:=n)
local notation "W" => fieldWord U masslessTuning 2
local notation "G" => gaugeDensity β U
local notation "B" => TwoCofactor.opposite U
local notation "P" => PairedCells.cell U (SpectralWindows.splitAt t) true
variable (b : Fin 2 → ℝ)
local notation "t₀" => min (b 0) (b 1)
local notation "Y" => Fin 2 → Slot n → ℂ
local notation "x" => least U
local notation "r" => Real.sqrt (TwoCofactor.ratio (least U))
local notation "Z" => ModeProduct.density β U 0
local notation "M" => ModeProduct.density β U 2
variable (F : Config n → Fin 2 → Slot n → ℂ)
local notation "H" => SharpVariation.sharp U β F
variable (a : ℝ) (ha : 0 < a) (hβ : 0 ≤ β) (E : Set (Config n))
    (hF : MeasurableMaximum.tests a (project b) F)
local notation "Q" => fun (A : Config n) (i : Fin 2) => smearedGluinoRow a (F A i)
local notation "law" => linkMeasure n
local notation "base" => Complex.re (denominator (n:=n) β masslessTuning)
local notation "V" => fun (A : Config n) => SharpVariation.sharp A β Q

include lo even ha hβ

theorem sharp :
    IsGreatest {y : ℝ | ∃ R, MeasurableMaximum.tests a (project b) R ∧
      y = absolute β R a E} (a * (∫ A in E, density β A b ∂law) / base) := by
  obtain ⟨R,p,t,_⟩ := (maximum β lo even b a ha hβ E).2.2
  refine ⟨⟨R,p,?_⟩,?_⟩
  · have m := sandwich β lo even b R a ha hβ E p
    exact le_antisymm (t ▸ m.1) m.2
  rintro y ⟨T,u,rfl⟩
  exact (sandwich β lo even b T a ha hβ E u).2

theorem original :
    IsGreatest {y : ℝ | ∃ R, MeasurableMaximum.tests a (project b) R ∧
      y = ‖actualU1SourceFunctional _ (MeasurableMaximum.request β lo even a ha hβ R)‖}
        (a * (∫ A, density β A b ∂law) / base) := by
  simpa only [Measure.restrict_univ] using
    MeasurableMaximum.actual β lo even a ha hβ (project b) _
      (maximum β lo even b a ha hβ Set.univ)

theorem simultaneous :
    ∃ R, MeasurableMaximum.tests a (project b) R ∧ ∀ S : Set (Config n),
      absolute β R a S = a * (∫ A in S, density β A b ∂law) / base ∧
      MeasurableMaximum.signed β a R S =
        ((a * (∫ A in S, density β A b ∂law) / base : ℝ) : ℂ) := by
  obtain ⟨R,p,t⟩ := MeasurableMaximum.attained β a ha (project b) _
    (realize β lo even b) (fun A => nonnegative β A b)
  rw [Real.sq_sqrt ha.le] at t
  refine ⟨R,p,fun S => ⟨?_,(t S).2⟩⟩
  have m := sandwich β lo even b R a ha hβ S p
  exact le_antisymm m.2 ((t S).1 ▸ m.1)

end

end
end XuGap.WeylMaximum
#print axioms XuGap.WeylMaximum.product
#print axioms XuGap.WeylMaximum.commute
#print axioms XuGap.WeylMaximum.preserve
#print axioms XuGap.WeylMaximum.partition
#print axioms XuGap.WeylMaximum.variation
#print axioms XuGap.WeylMaximum.resolved
#print axioms XuGap.WeylMaximum.summable
#print axioms XuGap.WeylMaximum.lower_bound
#print axioms XuGap.WeylMaximum.absolute
#print axioms XuGap.WeylMaximum.sandwich
#print axioms XuGap.WeylMaximum.sharp
#print axioms XuGap.WeylMaximum.original
#print axioms XuGap.WeylMaximum.simultaneous
