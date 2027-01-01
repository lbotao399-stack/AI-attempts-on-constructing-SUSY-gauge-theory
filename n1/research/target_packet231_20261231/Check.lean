import ActualHardTwoRotatedParent432
import ActualMinPhysicalComparisonColumns432
import ActualMinPhysicalSignedPlacementAverage432
import ActualPhysicalHalfWordPhase432
import ActualPhysicalUpperRead432
import ActualPrePointDirection432
import ActualPrePointQuaternionReflection432
import ActualPrePointNullQuotient432

/-! Full verification client for all 14 Packet 231/221/232/206 target modules
(8 top modules + 6 local support modules) over the 274-module upstream closure
(166 research171 + 15 research170 TargetReconstruction.Statements + 93 project).
Checks all 14 exact headline theorem signatures (no weakening); `verify.py`
dynamically appends axiom queries for every exported declaration in
`declarations.tsv`. -/

section HeadlineSignatures

open Paper TargetReconstruction
open scoped BigOperators Matrix

-- 1. ActualHardTwoRotatedParent432
example (N : ℕ+) (mask : Fin 4 → Bool) (x : Paper.Lattice N)
    (e : Step17Source.Occupied.HardTwo.ActualHardParity) :
    Step17Source.Occupied.HardTwo.hardMidParent N
      (Step17Source.Occupied.HardTwo.actualHardFineFlip N mask
        (Step17Source.Occupied.HardTwo.actualHardPhysicalParitySite N x e)) =
      Step17Source.Occupied.HardTwo.actualHardParityFlippedParent N mask x e :=
  Step17Source.Occupied.HardTwo.actualHardPositiveParentFlip N mask x e

example (N : ℕ+) (mask : Fin 4 → Bool) (y : Paper.Lattice (N * 2)) :
    Step17Source.Occupied.HardTwo.actualHardFlipLocalParent N mask
      (Step17Source.Occupied.HardTwo.actualHardFineFlip N mask y) =
      Step17Source.Occupied.HardTwo.actualHardMidFlip N mask
        (Step17Source.Occupied.HardTwo.hardMidParent N y) :=
  Step17Source.Occupied.HardTwo.actualHardFlipLocalParent_covariant N mask y

-- 2. ActualMinPhysicalComparisonColumns432
example {F : Type} [Fintype F] [DecidableEq F] (D : Matrix F F ℂ)
    (M : List (Matrix F F ℂ)) (hUnit : ∀ A ∈ M, IsUnit A)
    (hTurn : ∀ A ∈ M, A * D = D * A) :
    Step17Source.Occupied.Marked.actualMinOrderedInverse M * D =
      D * Step17Source.Occupied.Marked.actualMinOrderedInverse M :=
  Step17Source.Occupied.Marked.actualMinOrderedInverseCommutes D M hUnit hTurn

example {F : Type} [Fintype F] [DecidableEq F] (C1 C2 D1 D2 Draw : Matrix F F ℂ)
    (hC2 : IsUnit C2) (h1 : C1 * D1 = Draw * C1) (h2 : C2 * D2 = Draw * C2) :
    Step17Source.Occupied.Marked.actualCurrentComparisonU C1 C2 * D1 =
      D2 * Step17Source.Occupied.Marked.actualCurrentComparisonU C1 C2 :=
  Step17Source.Occupied.Marked.actualCurrentComparisonU_intertwines C1 C2 D1 D2 Draw hC2 h1 h2

-- 3. ActualMinPhysicalSignedPlacementAverage432
example {G F E : Type*} [Group G] [Fintype G] [Fintype F] [Fintype E]
    (DI : G → Matrix F F ℂ) (DO : G → Matrix E E ℂ)
    (hI : ∀ g h, DI (g * h) = DI g * DI h)
    (hO : ∀ g h, DO (g * h) = DO g * DO h)
    (T : Matrix E F ℂ) (h : G) :
    Step17Source.Occupied.Marked.actualPhysicalOrientationAverage DI DO T * DI h =
      DO h * Step17Source.Occupied.Marked.actualPhysicalOrientationAverage DI DO T :=
  Step17Source.Occupied.Marked.actualPhysicalOrientationAverage_intertwines DI DO hI hO T h

example {F E : Type*} [Fintype F] [Fintype E] [DecidableEq F]
    (R : Matrix E F ℂ) (M Din : Matrix F F ℂ) (Dout : Matrix E E ℂ)
    (hM : IsUnit M) (hR : R * Din = Dout * R) (hTurn : M * Din = Din * M) :
    (R * M⁻¹) * Din = Dout * (R * M⁻¹) :=
  Step17Source.Occupied.Marked.actualPhysicalNormalizedIntertwine R M Din Dout hM hR hTurn

-- 4. ActualPhysicalHalfWordPhase432
example {Q : Type} (v : Bool) (w : List (Bool × ActualHeatHalfWord432.Mat Q)) :
    ActualHeatHalfWord432.physicalReflectionPhase w * ActualHeatHalfWord432.wordPhase v w =
      (-ActualHeatHalfWord432.sign v) ^ w.length :=
  ActualHeatHalfWord432.physical_native_phase v w

example {Q : Type} (v : Bool) (w : List (Bool × ActualHeatHalfWord432.Mat Q))
    (h : v = ActualHeatHalfWord432.physicalParity w) :
    ActualHeatHalfWord432.physicalReflectionPhase w * ActualHeatHalfWord432.wordPhase v w = 1 :=
  ActualHeatHalfWord432.physical_phase_survives v w h

-- 5. ActualPhysicalUpperRead432
example {Q : Type} [Fintype Q] [DecidableEq Q] (w z : List (Bool × Q))
    (M : TwistedVacuum.Carrier Q) (r : TwistedVacuum.State Q) :
    ActualHeatHalfWord432.physicalReflectionPhase (TwistedVacuum.nativeWordMatrices w) *
      (TwistedVacuum.nativeUpperAction w (TwistedVacuum.nativeLowerAction z M)) r r =
      (TwistedVacuum.nativeLowerEnd z * M * (TwistedVacuum.nativeLowerEnd w)ᴴ) r r :=
  TwistedVacuum.native_physical_pair_word w z M r

example {Q J K : Type} [Fintype Q] [DecidableEq Q] [Fintype J] [Fintype K]
    (w : J → List (Bool × Q)) (z : K → List (Bool × Q))
    (c : J → ℂ) (d : K → ℂ) (M : TwistedVacuum.Carrier Q) (r : TwistedVacuum.State Q) :
    (∑ i, ∑ j, star (c i) * d j *
      ActualHeatHalfWord432.physicalReflectionPhase (TwistedVacuum.nativeWordMatrices (w i)) *
      (TwistedVacuum.nativeUpperAction (w i) (TwistedVacuum.nativeLowerAction (z j) M)) r r) =
      (TwistedVacuum.physicalHalfPolynomialEnd z d * M *
        (TwistedVacuum.physicalHalfPolynomialEnd w c)ᴴ) r r :=
  TwistedVacuum.native_physical_pair_polynomial w z c d M r

-- 6. ActualPrePointDirection432
example (m : ℕ) (x : Fin m → Space) (hx : Function.Injective x) :
    ∃ (A B : SL2) (y : Fin m → Space),
      A.val ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧ B.val ∈ Matrix.unitaryGroup (Fin 2) ℂ ∧
      (∀ j, quaternion (y j) = A.val * quaternion (x j) * B.valᵀ) ∧
      Function.Injective (fun j => y j 3) :=
  TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualDistinctTimeSpinFrame m x hx

-- 7. ActualPrePointQuaternionReflection432
example (A B A' B' : SL2) (hA : TargetReconstruction.IsConj B A') (hB : TargetReconstruction.IsConj A B')
    (y z : Space) (h : quaternion z = A.val * quaternion y * B.valᵀ) :
    quaternion (flip z) = A'.val * quaternion (flip y) * B'.valᵀ :=
  TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualQuaternionReflectTurn
    A B A' B' hA hB y z h

-- 8. ActualPrePointNullQuotient432
example {V : Type} [AddCommGroup V] [Module ℂ V] (G : Points V)
    (v : TargetReconstruction.Reconstruction.ActualSelected.PrePoint.ActualPointQuotient G)
    (h : IsNull
      (TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualQuotientPoints G) v) :
    v = 0 :=
  TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualQuotientNullZero G v h

example {V : Type} [AddCommGroup V] [Module ℂ V] (W : Word V → ℂ) (G : Points V)
    (hread : ∀ k (w : Fin k → V) (η : Fin k → Test),
      Disjoined (List.ofFn fun i => (w i, η i)) →
      W (List.ofFn fun i => (w i, η i)) =
        ∫ y : Fin k → Space, (∏ i, η i (y i)) * G k y w)
    (hpoint : ∀ k (x : Fin k → Space), Function.Injective x →
      ∀ w, IsPointValue W x w (G k x w)) (a : V) :
    TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualSeparatedSmearedNull W a ↔
      IsNull G a :=
  TargetReconstruction.Reconstruction.ActualSelected.PrePoint.actualSeparatedNullIffPointNull
    W G hread hpoint a

end HeadlineSignatures
