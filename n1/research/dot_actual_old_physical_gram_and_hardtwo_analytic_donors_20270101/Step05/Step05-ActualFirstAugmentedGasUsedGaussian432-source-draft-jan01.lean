import Step05ActualFirstAugmentedGasOwnWindowRead432
import ActualOldCompleteUsedGaussianDensity432

/-! Exact original Lemma11 same-law Gaussian factorization on the
ACTUAL augmented first graph with every true physical Used own
window attached. Full selected mean/Gram/cov unchanged. Only the
principal Used density is split over original ActualPhysicalComponent
fibers, not raw physical fields or unregistered path factors. -/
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

/-- Original actual all-used principal covariance marginal
factorized on genuine full selected decorated component fibers.
The physical y scaling enters β/y exactly once, including the
same complex partition phase. -/
theorem actualFirstAugmentedGasUsedGaussian432(y:ℝ)(hy:0<y)(β:ℂ)(hβ:0<β.re)
    (hCov:(w.cov A).PosDef)(z:Used→ℝ):
    let Cov:=(actualUsedCoordinateWindow w Used).cov A
    (∫u:{i:I // i∉Used}→ℝ,
      actualComplexDensity (y⁻¹ • (w.cov A)⁻¹) β
        (Sum.elim z u∘(actualUsedUnusedEquiv Used).symm))=
      ∏c:Comp,actualComplexDensity (y⁻¹ • (Cov.toSquareBlock p c)⁻¹) β
        (fun i:{i:Used // p i=c}=>z i.1):=by
  classical
  intro Cov
  simp_rw [actualOldDensityScale432]
  have hb:0<(β*(y⁻¹:ℝ)).re:=by
    simp only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    exact mul_pos hβ (inv_pos.2 hy)
  rw [actualUsedMarginalFromFullWindows w A Used hCov _ hb z]
  unfold actualComplexDensity
  exact actualPhysicalUsedGaussianDensity N M L cutN Aug D
    (actualFirstNativeUsedSite432 N cutF) zread w A
    (actualFirstAugmentedGasWindowReceipt432 N M L cutF cutN w F CF CC Bank n oldRead routeRead T)
    hCov _ hb z

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualFirstAugmentedGasUsedGaussian432
