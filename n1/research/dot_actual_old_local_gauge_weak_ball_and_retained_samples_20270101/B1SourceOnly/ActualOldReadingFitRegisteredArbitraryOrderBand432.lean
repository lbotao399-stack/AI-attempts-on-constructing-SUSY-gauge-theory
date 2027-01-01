import ActualOldReadingFitPhysicalPureRegisteredTests432

/-! Fields scheme of order D may require m≥D−1 convolutions.
The actual measured/smooth Table source uses the original
literal Band alias formula with actual convolution count.
No fixed m=4 inference for all D. -/
noncomputable section
namespace ReadingFit
open WeightTurn LatticeGap
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
open scoped ContDiff

inductive ActualOldRegisteredKernel432
  | measured
  | smooth (m:ℕ)

def ActualOldRegisteredKernel432.power:ActualOldRegisteredKernel432→ℕ
  | .measured=>1
  | .smooth m=>m

def ActualOldRegisteredKernel432.transfer(M:ℕ):ActualOldRegisteredKernel432→ℝ
  | .measured=>2/((M:ℝ)+1)
  | .smooth _=>1/(M:ℝ)

variable (K:ActualOldRegisteredKernel432)(M:ℕ)[NeZero M]

theorem actualOldRegisteredKernelTransferPos432:0<K.transfer M:=by
  cases K <;> have h:(0:ℝ)<M:=by exact_mod_cast NeZero.pos M
             <;> unfold ActualOldRegisteredKernel432.transfer <;> positivity

def actualOldRegisteredPhysicalTable432:Symbol:=coeffs (band M K.power (K.transfer M))

theorem actualOldRegisteredPhysicalTable_origin432:
    AtOrigin (actualOldRegisteredPhysicalTable432 K M):=by
  intro i j
  rw [actualOldRegisteredPhysicalTable432,value_coeff]
  exact minus _ _ _ _ _

theorem actualOldRegisteredPhysicalTable_smooth432(i j:Fin 4):
    ContDiffAt ℝ ∞ (fun p=>band M K.power (K.transfer M) p i j) 0:=
  smooth_entry M K.power _ (actualOldRegisteredKernelTransferPos432 K M).ne' i j

theorem actualOldRegisteredPhysicalTable_first432(μ i j:Fin 4):
    actualOldRegisteredPhysicalTable432 K M (first μ) i j=
      vertex μ i j/(2*(M:ℂ)*K.transfer M):=by
  rw [actualOldRegisteredPhysicalTable432,one_coeff]
  exact (first_entry M K.power _ (actualOldRegisteredKernelTransferPos432 K M).ne' μ i j).deriv

theorem actualOldRegisteredPhysicalTable_onto432(d:ℕ):
    (through d).map (project (actualOldRegisteredPhysicalTable432 K M))=through d:=
  (actualOldRegisteredPhysicalTable_origin432 K M).onto d

theorem actualOldRegisteredPhysicalTable_measured432:
    actualOldRegisteredPhysicalTable432 (.measured) M=table .measured M:=rfl

theorem actualOldRegisteredPhysicalTable_smoothFour432:
    actualOldRegisteredPhysicalTable432 (.smooth 4) M=table .smooth M:=rfl

end ReadingFit
