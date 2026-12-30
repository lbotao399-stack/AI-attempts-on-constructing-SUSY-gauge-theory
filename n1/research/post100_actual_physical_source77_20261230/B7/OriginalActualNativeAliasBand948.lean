import OriginalActualNativeResolvedFreeMatrix948
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

set_option maxRecDepth 8000
set_option maxHeartbeats 500000
open scoped Matrix BigOperators
namespace XuGap.OriginalActualNativeFreeMatrix948
open ActualFiniteSU2OverlapU01 OriginalActualFreeSpinBand948 OriginalActualFreeDFT948
noncomputable section
variable (n:ℕ) [NeZero n]

/-- Exact two original source columns, never an independently
renormalized replacement. -/
inductive BandColumn
  | measured | smooth

def columnOrder : BandColumn→ℕ
  | .measured => 1
  | .smooth => 4

def theta (c:BandColumn) (M:ℕ) : ℝ :=
  match c with
  | .measured => 2/((M:ℝ)+1)
  | .smooth => 1/(M:ℝ)

def wilsonK (q:Fin 4→ℝ) : ℝ := -1+∑ μ, (1-Real.cos (q μ))
def omegaSquared (q:Fin 4→ℝ) : ℝ :=
  (wilsonK q)^2+∑ μ, (Real.sin (q μ))^2

def boxRatio (M:ℕ) (q:ℝ) : ℝ :=
  if Real.sin (q/2)=0 then 1
  else Real.sin ((M:ℝ)*q/2)/((M:ℝ)*Real.sin (q/2))

def boxFactor (M:ℕ) (q:Fin 4→ℝ) : ℝ := ∏ μ,boxRatio M (q μ)

def aliasMomentum (M:ℕ) (p:Fin 4→ℝ) (r:Fin 4→Fin M) (μ:Fin 4) : ℝ :=
  (p μ+2*Real.pi*(r μ).val)/(M:ℝ)

/-- The whole actual measured/smooth alias family of Bands(2).
Canonical nonnegative alias representatives are equivalent to the
primary centered ones by periodicity at odd M; no alias is removed.
This real formula is used away from p=0. -/
def aliasVector (M:ℕ) (c:BandColumn) (p:Fin 4→ℝ) (μ:Fin 4) : ℝ :=
  theta c M*∑ r:Fin 4→Fin M,
    (boxFactor M (aliasMomentum M p r))^(2*columnOrder c) *
      (Real.sin (aliasMomentum M p r μ)/
        (Real.sqrt (omegaSquared (aliasMomentum M p r))+wilsonK (aliasMomentum M p r)))

def nativeMomentum (b:Fin 4→Bool) (x y z w:Mesh n) (μ:Fin 4) : ℝ :=
  (2*Real.pi*((![x,y,z,w] μ).val:ℝ)+
    (if b μ then Real.pi else 0))/(n:ℝ)

def actualSample (M:ℕ) (c:BandColumn) (b:Fin 4→Bool) (x y z w:Mesh n) :
    Option (Fin 4→ℝ) :=
  if ∀ μ,nativeMomentum n b x y z w μ=0 then none
  else some (aliasVector M c (nativeMomentum n b x y z w))

/-- Actual original finite sampled band matrix from the complete
written numerical alias formula, not supplied v or hflat. At zero
the sample uses the primary (4) removable −Γ. -/
def actualSampledMatrix (M:ℕ) (c:BandColumn) (b:Fin 4→Bool) : Op n :=
  resolvedMatrix n b (actualSample n M c b)

theorem actualSampledMatrix_sq (M:ℕ) (c:BandColumn) (b:Fin 4→Bool) :
    actualSampledMatrix n M c b*actualSampledMatrix n M c b=1 :=
  resolvedMatrix_sq _ _ _

end
end XuGap.OriginalActualNativeFreeMatrix948
#print axioms XuGap.OriginalActualNativeFreeMatrix948.actualSampledMatrix_sq
