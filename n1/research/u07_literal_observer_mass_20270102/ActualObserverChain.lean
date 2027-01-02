import n1.research.u07_literal_observer_mass_20270102.ActualObserverCompose

/-!
Arbitrary finite depth of the literal original field-column product.
The carrier contains one actual gauge configuration at each lattice
size and the original L,J of that step. It does not assert existence
of a generated/fitted history or impose independence of these fields.
Every summand remains the precise ordered digit/path label of the
original stage. The physical wave scalars are retained separately.
-/
noncomputable section
open scoped Matrix BigOperators
open Finset
namespace U07ActualObserverChain
open XuGap.ActualFiniteSU2OverlapU01
open U07NativeBinding U07ActualObserverCompose

inductive GaugeChain : ℕ → ℕ → Type where
  | nil (n : ℕ) : GaugeChain n n
  | step {n k : ℕ} (L J : ℕ) (hJ : 6 ≤ J)
      (hL : NeZero L) (hFine : NeZero (n*L))
      (U : Config (n*L)) (wave : ℝ) (rest : GaugeChain (n*L) k) :
      GaugeChain n k

def ratio {n k : ℕ} : GaugeChain n k → ℕ
  | .nil _ => 1
  | .step L _ _ _ _ _ _ rest => L * ratio rest

def totalWave {n k : ℕ} : GaugeChain n k → ℝ
  | .nil _ => 0
  | .step _ _ _ _ _ _ w rest => w + totalWave rest

theorem ratio_pos {n k : ℕ} (C : GaugeChain n k) : 0 < ratio C := by
  induction C with
  | nil => norm_num [ratio]
  | step L J hJ hL hFine U w rest ih =>
    letI := hL
    have h : 0 < L := Nat.pos_of_ne_zero (NeZero.ne L)
    exact Nat.mul_pos h ih

theorem literal_size {n k : ℕ} (C : GaugeChain n k) : n * ratio C = k := by
  induction C with
  | nil => simp [ratio]
  | step L J hJ hL hFine U w rest ih =>
    rw [ratio,← Nat.mul_assoc,ih]

@[reducible] def Roster {n k : ℕ} : GaugeChain n k → Type
  | .nil _ => Unit
  | @GaugeChain.step n _ L J _ _ _ _ _ rest =>
    StepLabel n L (StageBoxTail L J) × Roster rest

@[reducible] def rosterFintype {n k : ℕ} (C : GaugeChain n k) : Fintype (Roster C) :=
  match C with
  | .nil _ => inferInstanceAs (Fintype Unit)
  | @GaugeChain.step n _ L J _ _ _ _ _ rest =>
      letI := rosterFintype rest
      inferInstanceAs (Fintype (StepLabel n L (StageBoxTail L J) × Roster rest))

instance {n k : ℕ} (C : GaugeChain n k) : Fintype (Roster C) := rosterFintype C

def pathWeight {n k : ℕ} (C : GaugeChain n k) : Site n → Site k → Roster C → ℝ :=
  match C with
  | .nil _ => fun r z _ => if r=z then 1 else 0
  | @GaugeChain.step n _ L J _ hL hFine _ _ rest =>
      letI := hL
      letI := hFine
      fun r z a =>
        actualStepWeight n L (originalBoxOffset n L (J-2)) r a.1 *
          pathWeight rest a.1.1 z a.2

def pathTransport {n k : ℕ} (C : GaugeChain n k) : Site n → Roster C → C12 :=
  match C with
  | .nil _ => fun _ _ => 1
  | @GaugeChain.step n _ L J _ hL hFine U _ rest =>
      letI := hL
      letI := hFine
      fun r a =>
        actualPath U (originalPathSteps n L (J-2) a.1.2.1 r a.1.2.2) *
          pathTransport rest a.1.1 a.2

/-- The scalar normalized row of the literal chain. -/
def probabilityBlock {n k : ℕ} (C : GaugeChain n k) : Site n → Site k → ℝ :=
  match C with
  | .nil _ => fun r z => if r=z then 1 else 0
  | @GaugeChain.step n _ L J _ hL hFine _ _ rest =>
      letI := hL
      letI := hFine
      fun r z => ∑ y : Site (n*L),
        endpointMass n L (originalBoxOffset n L (J-2)) r y *
          probabilityBlock rest y z

/-- Product of the original actual field columns with the explicitly
removed scalar factors. No gauge-dependent selection of their paths. -/
def orderedBlock {n k : ℕ} (C : GaugeChain n k) : Site n → Site k → C12 :=
  match C with
  | .nil _ => fun r z => if r=z then 1 else 0
  | @GaugeChain.step n _ L J _ hL hFine U _ rest =>
      letI := hL
      letI := hFine
      fun r z => ∑ y : Site (n*L),
        originalStageBlock n L J U r y * orderedBlock rest y z

theorem pathWeight_nonneg {n k : ℕ} (C : GaugeChain n k) :
    ∀ (r : Site n) (z : Site k) (a : Roster C), 0 ≤ pathWeight C r z a := by
  induction C with
  | nil =>
    intro r z a
    unfold pathWeight
    split <;> norm_num
  | step L J hJ hL hFine U w rest ih =>
    intro r z a
    letI := hL
    letI := hFine
    unfold pathWeight
    apply mul_nonneg _ (ih a.1.1 z a.2)
    unfold actualStepWeight
    split <;> positivity

theorem pathTransport_unitary {n k : ℕ} (C : GaugeChain n k) :
    ∀ (r : Site n) (a : Roster C), star (pathTransport C r a) * pathTransport C r a = 1 := by
  induction C with
  | nil => intro r a; simp [pathTransport]
  | @step n k L J hJ hL hFine U w rest ih =>
    intro r a
    letI := hL
    letI := hFine
    unfold pathTransport
    have h1 := original_path_unitary n L (J-2) U a.1.2.1 r a.1.2.2
    have h2 := ih a.1.1 a.2
    rw [star_mul,mul_assoc,← mul_assoc (star (actualPath U
      (originalPathSteps n L (J-2) a.1.2.1 r a.1.2.2))),h1,one_mul,h2]

theorem probabilityBlock_eq_roster {n k : ℕ} (C : GaugeChain n k) :
    ∀ (r : Site n) (z : Site k),
      probabilityBlock C r z = ∑ a : Roster C, pathWeight C r z a := by
  induction C with
  | nil n =>
    intro r z
    change (if r=z then (1:ℝ) else 0) =
      ∑ _a : Unit, if r=z then (1:ℝ) else 0
    simp
  | @step n k L J hJ hL hFine U w rest ih =>
    intro r z
    letI := hL
    letI := hFine
    change (∑ y, endpointMass n L (originalBoxOffset n L (J-2)) r y *
          probabilityBlock rest y z) =
      ∑ a : StepLabel n L (StageBoxTail L J) × Roster rest,
        actualStepWeight n L (originalBoxOffset n L (J-2)) r a.1 *
          pathWeight rest a.1.1 z a.2
    conv_rhs => rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum,← ih,endpointMass]
    conv_rhs => rw [Fintype.sum_prod_type]
    simp only [Finset.sum_mul]

theorem orderedBlock_eq_roster {n k : ℕ} (C : GaugeChain n k) :
    ∀ (r : Site n) (z : Site k), orderedBlock C r z =
      ∑ a : Roster C, (pathWeight C r z a:ℂ) • pathTransport C r a := by
  induction C with
  | nil n =>
    intro r z
    change (if r=z then (1:C12) else 0) =
      ∑ _a : Unit, (Complex.ofReal (if r=z then (1:ℝ) else 0)) • (1:C12)
    by_cases h : r=z <;> simp [h]
  | @step n k L J hJ hL hFine U w rest ih =>
    intro r z
    letI := hL
    letI := hFine
    change (∑ y, originalStageBlock n L J U r y * orderedBlock rest y z) =
      ∑ a : StepLabel n L (StageBoxTail L J) × Roster rest,
        (Complex.ofReal (actualStepWeight n L (originalBoxOffset n L (J-2)) r a.1 *
          pathWeight rest a.1.1 z a.2)) •
          (actualPath U (originalPathSteps n L (J-2) a.1.2.1 r a.1.2.2) *
            pathTransport rest a.1.1 a.2)
    conv_rhs => rw [Fintype.sum_prod_type]
    unfold originalStageBlock pathBlock
    simp only [ih,Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,
      Complex.ofReal_mul]
    simp only [Finset.smul_sum,smul_smul]
    conv_rhs => rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    exact congrArg (fun c : ℂ => c •
      (actualPath U (originalPathSteps n L (J-2) a.1 r a.2) *
        pathTransport rest x b)) (mul_comm _ _)

theorem probabilityBlock_row {n k : ℕ} (C : GaugeChain n k) :
    ∀ r : Site n, (∑ z,probabilityBlock C r z) = 1 := by
  induction C with
  | nil => intro r; simp [probabilityBlock]
  | @step n k L J hJ hL hFine U w rest ih =>
    intro r
    letI := hL
    letI := hFine
    unfold probabilityBlock
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum,ih,mul_one]
    exact endpoint_row n L (originalBoxOffset n L (J-2)) r

theorem probabilityBlock_column {n k : ℕ} (C : GaugeChain n k) :
    ∀ z : Site k, (ratio C:ℝ)^4 * (∑ r, probabilityBlock C r z) = 1 := by
  induction C with
  | nil => intro z; simp [ratio,probabilityBlock]
  | @step n k L J hJ hL hFine U w rest ih =>
    intro z
    letI := hL
    letI := hFine
    simp only [ratio,Nat.cast_mul,mul_pow,probabilityBlock]
    rw [Finset.sum_comm]
    calc
      _ = (ratio rest:ℝ)^4 *
          (∑ y, ((L:ℝ)^4 *
            ∑ r, endpointMass n L (originalBoxOffset n L (J-2)) r y) *
              probabilityBlock rest y z) := by
        simp only [Finset.mul_sum,Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro y _
        apply Finset.sum_congr rfl
        intro r _
        ring
      _ = 1 := by
        simp only [endpoint_column,one_mul,ih]

theorem literal_path_row {n k : ℕ} (C : GaugeChain n k) (r : Site n) :
    (∑ z, ∑ a : Roster C, pathWeight C r z a) = 1 := by
  simpa only [← probabilityBlock_eq_roster] using probabilityBlock_row C r

theorem literal_path_column {n k : ℕ} (C : GaugeChain n k) (z : Site k) :
    (ratio C:ℝ)^4 * (∑ r, ∑ a : Roster C, pathWeight C r z a) = 1 := by
  simpa only [← probabilityBlock_eq_roster] using probabilityBlock_column C z

/-- Full scalar-normalization factor, compared with the product's
Euclidean counting norm scale R². This retains every wave coefficient. -/
def normalizedPhysicalFactor {n k : ℕ} : GaugeChain n k → ℝ
  | .nil _ => 1
  | .step L _ _ _ _ _ w rest => physicalScale (L:ℝ) w * normalizedPhysicalFactor rest

theorem normalizedPhysicalFactor_eq {n k : ℕ} (C : GaugeChain n k) :
    normalizedPhysicalFactor C = physicalScale (ratio C:ℝ) (totalWave C) := by
  induction C with
  | nil => simp [normalizedPhysicalFactor,physicalScale,ratio,totalWave]
  | step L J hJ hL hFine U w rest ih =>
    simp only [normalizedPhysicalFactor,ratio,totalWave,ih,Nat.cast_mul]
    letI := hL
    exact physicalScale_mul (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne L))

#print axioms U07ActualObserverChain.ratio_pos
#print axioms U07ActualObserverChain.literal_size
#print axioms U07ActualObserverChain.pathWeight_nonneg
#print axioms U07ActualObserverChain.pathTransport_unitary
#print axioms U07ActualObserverChain.probabilityBlock_eq_roster
#print axioms U07ActualObserverChain.orderedBlock_eq_roster
#print axioms U07ActualObserverChain.probabilityBlock_row
#print axioms U07ActualObserverChain.probabilityBlock_column
#print axioms U07ActualObserverChain.literal_path_row
#print axioms U07ActualObserverChain.literal_path_column
#print axioms U07ActualObserverChain.normalizedPhysicalFactor_eq
end U07ActualObserverChain
