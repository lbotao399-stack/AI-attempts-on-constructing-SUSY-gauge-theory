import Step05ActualFirstAugmentedGasUsedGaussian432
import Step05ActualFirstAugmentedGasLocalUsedFiber432
import ActualOldVisibleFirstRawPhysicalBranchGrade432

/-! Actual first augmented selected graph and original Γ-local principal
Used covariance block. The full actual physical complete branch vector
is integrated against precisely that density, once. The complete
numbered raw/old/comparison assignment sum has already used its
actual original scalar factors. The original graph is not recomputed. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.Sprint19 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualRepairReferenceCell851
open Matrix MeasureTheory
open scoped BigOperators Matrix
variable (N M:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩
local instance : NeZero M.val:=⟨M.ne_zero⟩
local instance : NeZero (N*2).val:=⟨(N*2).ne_zero⟩
variable (L:ℕ)(cutF:Paper.Lattice (N*2))(cutN:Paper.Lattice N)
variable {I RR:Type}[Fintype I][DecidableEq I][Fintype RR]
variable (w:Windows I (Link (N*2).val×Fin 3))(A:Rows (Link (N*2).val×Fin 3) RR)
variable {FineCell CoarseCell:Type}(F:ActualAuxiliaryForestPaths N.val)
variable (CF:CellComplex (n:=(N*2).val)(Cell:=FineCell))
variable (CC:CellComplex (n:=M.val)(Cell:=CoarseCell))
variable {Seed K Optional:Type*}[DecidableEq Seed][DecidableEq K][DecidableEq Optional]
variable (Bank:ActualFiniteGasSelection (Seed:=Seed)(K:=K)(Optional:=Optional))(n:ℕ)
local notation "Aug"=>actualWickAugmentedBank Bank n
local notation "Key"=>ActualSelectedGasKey Aug
variable (oldRead:ActualSelectedGasKey Bank→ActualOutputDecoratedRead N M)
variable (routeRead:Fin n→ActualOutputDecoratedRead N M)
variable (T:Key→ActualFirstCompleteSupportRecord432 N M (I:=I))
local notation "D"=>actualFirstAugmentedGasWithWindows432 N M L cutF cutN w F CF CC Bank n oldRead routeRead T
local notation "zread"=>actualFirstAugmentedGasZRead432 N M L cutF cutN w F CF Bank n T
local notation "Used"=>actualSelectedUsedCoordinates zread
local notation "Comp"=>ActualPhysicalComponent N M L cutN Aug D
local notation "p"=>actualPhysicalUsedComponent N M L cutN Aug D zread

open OriginalActualThreeListArgumentMatrices948 XuGap.ActualExteriorCoefficientRead851
variable [LinearOrder (SignedSlot (Slot M.val))]
local notation "Out" => SignedSlot (Slot M.val)
local notation "Fiber" c => {i : Used // p i = c}

def actualVisibleFirstAugmentedUsedVector432
    (c : Comp) (y : ℝ) (β : ℂ)
    (V : (Fiber c → ℝ) → CoeffExt (Out:=Out)) : CoeffExt (Out:=Out) :=
  let Cov := (actualUsedCoordinateWindow w Used).cov A
  actualCoefficientIntegral volume (fun z =>
    actualComplexDensity (y⁻¹ • (Cov.toSquareBlock p c)⁻¹) β z • V z)

theorem actualVisibleFirstAugmentedUsedVector_grade432
    (c : Comp) (y : ℝ) (β : ℂ) (q : ZMod 4)
    {J : Type*} [Fintype J]
    (V : (Fiber c → ℝ) → J → CoeffExt (Out:=Out))
    (hGrade : ∀ z j, actualOldExteriorCharge432 actualOldSignedCharge432 q (V z j)) :
    actualOldExteriorCharge432 actualOldSignedCharge432 q
      (actualVisibleFirstAugmentedUsedVector432 N M L cutF cutN w A F CF CC
        Bank n oldRead routeRead T c y β (fun z => ∑ j, V z j)) := by
  unfold actualVisibleFirstAugmentedUsedVector432
  apply actualOldCoefficientIntegralCharge432
  intro z
  apply actualOldExteriorChargeSmul432
  intro out hn
  by_contra hBad
  apply hn
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  by_contra hLive
  exact hBad (hGrade z j out hLive)

/-- The exact full original all-Used covariance marginal factorization
is used by this receiver: it names the SAME c-fiber density. The local
source must depend only on that genuine component's Used fiber, with
the original complete own-window/route-read receipt. -/
theorem actualVisibleFirstAugmentedUsedDensity432
    (y : ℝ) (hy : 0 < y) (β : ℂ) (hβ : 0 < β.re)
    (hCov : (w.cov A).PosDef) (z : Used → ℝ) :
    let Cov := (actualUsedCoordinateWindow w Used).cov A
    (∫ u : {i : I // i ∉ Used} → ℝ,
      actualComplexDensity (y⁻¹ • (w.cov A)⁻¹) β
        (Sum.elim z u ∘ (actualUsedUnusedEquiv Used).symm)) =
      ∏ c : Comp, actualComplexDensity (y⁻¹ • (Cov.toSquareBlock p c)⁻¹) β
        (fun i : Fiber c => z i.1) :=
  actualFirstAugmentedGasUsedGaussian432 N M L cutF cutN w A F CF CC
    Bank n oldRead routeRead T y hy β hβ hCov z

end Step17Source.Occupied.Marked
