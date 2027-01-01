import ActualOldOccupiedInheritedGuardedPrior432

/-! Actual original occupied per-numbered E linear split
positive price. Raw/principal/companion are central scalars
times the SAME actual prior E. Under strict remote margin
and real profile [0,1], both remote pieces are NONNEGATIVE
and sum raw at each chart, so no extra factor two is needed
at that point. Common chart-wide positive prices and shared
rare grouping remain distinct from this exact pointwise fact.
Source-only. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualMicroscopicRowsU01
open OriginalActualThreeListArgumentMatrices948
open XuGap.ActualExteriorCoefficientRead851
noncomputable section
variable {N:ℕ+}
local instance : NeZero N.val:=⟨N.ne_zero⟩
variable [LinearOrder (SignedSlot (Slot N.val))]
local notation "Ext"=>OldInheritedExt432 N.val

def actualOldOccupiedERawScalar432(good:Bool)(hard:ℝ):ℝ:=
  if good=true then hard else 0

def actualOldOccupiedEVariantScalar432(v:ActualOldOccupiedEVariant432)
    (good:Bool)(hard int:ℝ):ℝ:=
  match v with
  | .raw=>actualOldOccupiedERawScalar432 good hard
  | .principal=>int*hard
  | .companion=>actualOldOccupiedERawScalar432 good hard-int*hard

theorem actualOldOccupiedEVariantScalarEq432(v:ActualOldOccupiedEVariant432)
    (good:Bool)(hard int:ℝ)(F:Ext):
    actualOldOccupiedESelected432 v good hard int F=
      (actualOldOccupiedEVariantScalar432 v good hard int:ℂ) • F:=by
  cases v <;> by_cases hg:good=true <;> by_cases hh:hard=0 <;> by_cases hi:int=0 <;>
    simp [actualOldOccupiedESelected432,actualOldOccupiedERaw432,actualOldOccupiedEPrincipal432,
      actualOldOccupiedEVariantScalar432,actualOldOccupiedERawScalar432,hg,hh,hi,sub_smul]

theorem actualOldOccupiedEVariantScalarBounds432(v:ActualOldOccupiedEVariant432)
    (good:Bool)(hard int:ℝ)(hh0:0≤hard)(hh1:hard≤1)(hi0:0≤int)(hi1:int≤1)
    (hm:int≠0→good=true∧hard=1):
    0≤actualOldOccupiedEVariantScalar432 v good hard int ∧
      actualOldOccupiedEVariantScalar432 v good hard int≤1:=by
  cases v
  · by_cases hg:good=true <;> simp [actualOldOccupiedEVariantScalar432,
      actualOldOccupiedERawScalar432,hg,hh0,hh1]
  · simp only [actualOldOccupiedEVariantScalar432]
    exact ⟨mul_nonneg hi0 hh0,mul_le_one₀ hi0 hi1 hh0 hh1⟩
  · by_cases hi:int=0
    · by_cases hg:good=true <;> simp [actualOldOccupiedEVariantScalar432,
        actualOldOccupiedERawScalar432,hg,hh0,hh1,hi]
    · have H:=hm hi
      simp [actualOldOccupiedEVariantScalar432,actualOldOccupiedERawScalar432,H.1,H.2]
      constructor <;> linarith

theorem actualOldOccupiedEPointBasisCap432(v:ActualOldOccupiedEVariant432)
    (good:Bool)(hard int:ℝ)(F:Ext)(B:Finset (SignedSlot (Slot N.val)))
    (cap:ℝ)(hcap:‖actualOutputCoefficient B F‖≤cap)
    (hh0:0≤hard)(hh1:hard≤1)(hi0:0≤int)(hi1:int≤1)
    (hm:int≠0→good=true∧hard=1):
    ‖actualOutputCoefficient B (actualOldOccupiedESelected432 v good hard int F)‖≤cap:=by
  rw [actualOldOccupiedEVariantScalarEq432,map_smul,smul_eq_mul,norm_mul,
    Complex.norm_real,Real.norm_eq_abs]
  obtain ⟨h0,h1⟩:=actualOldOccupiedEVariantScalarBounds432 v good hard int hh0 hh1 hi0 hi1 hm
  rw [abs_of_nonneg h0]
  exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans hcap

theorem actualOldOccupiedERemoteScalarPartition432(good:Bool)(hard int:ℝ):
    actualOldOccupiedEVariantScalar432 .principal good hard int+
      actualOldOccupiedEVariantScalar432 .companion good hard int=
      actualOldOccupiedERawScalar432 good hard:=by
  simp [actualOldOccupiedEVariantScalar432]
end
end Step17Source.Occupied.Marked