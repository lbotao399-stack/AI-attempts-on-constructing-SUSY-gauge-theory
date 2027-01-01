import ActualPaperWilsonNativePressureScalar432
import ActualPaperNativeRootedScalar432
import ActualPaperNativeFrozenComplexPacket432
import ActualPaperNativeRootedHolomorphic432
import ActualPaperNativeMewComplexPrefix432
import ActualPaperNativeRootedPhysicalPressForce432
import ActualPaperNativeRootedLocusIndependent432
set_option autoImplicit false
namespace Paper.NativeStartupPrefix432
open YM YM.CF YM.CF.Cube YM.CF.Scree YM.CF.Skye  YM.RG YM.Lattice YM.WilsonStartup YM.Ac
open scoped Classical BigOperators Topology ComplexConjugate Paper.NativeMewPrefix432
noncomputable section
variable {n:Side}
-- Exact source-prefix shape from actual Correction:
-- Corr = RegBudget × ForceBudget, Pair = α × α;
-- holomorphy pointwise on gauge fields, not complexified gauge fields.
abbrev Corr (s:Side):= RegBudget s × ForceBudget s
abbrev Pair (α:Type*) := α × α
namespace Pair
variable {X:Type*}[AddCommGroup X][Module ℂ X]
abbrev plus(u:Pair X):=u.1+Complex.I • u.2
abbrev minus(u:Pair X):=u.1-Complex.I • u.2
end Pair
def Holo (S:Set ℂ){X:Type*}[NormedAddCommGroup X][NormedSpace ℂ X](f:ℂ→Pair X):Prop:=
  DifferentiableOn ℂ (fun z=>Pair.plus (f z)) S∧
  DifferentiableOn ℂ (fun z=>Pair.minus (f (starRingEnd ℂ z))) ((starRingEnd ℂ) ⁻¹' S)
def HoloCorr (S:Set ℂ)(f:ℂ→Pair (Corr n)):Prop:=
  (∀i v,Holo S fun z=>((f z).1.1 i v,(f z).2.1 i v))∧
  ∀i v,Holo S fun z=>((f z).1.2 i v,(f z).2.2 i v)

/-- Actual physical native regular array; original native scalar mold body
and rooted support map. -/
def actualPaperNativePhysicalRegular432(c:Clip)(β:ℝ):RegBudget n:=
  fun X U=>actualPaperNativeMold432 n (actualPaperNativeRootedScalar432 c β X U)
/-- Exact complex continuation of the same actual rooted force packet.
Invalid coverage labels get zero; the fixed support root split is real. -/
def actualPaperNativePhysicalForceComplex432(c:Clip)(b:BudgetPoint)(z:ℂ)(r:ℝ)(X:Force n)(U:Orbit n):ℂ:=
  if Spark (pad b) X.val.2∧X.val.1.val.2=region b X.val.2 then
    actualPaperNativeFrozenComplexPacket432 c b z r X.val.2 U.1/(X.val.1.val.2).card else 0
def actualPaperNativePhysicalForceRe432(c:Clip)(b:BudgetPoint)(z:ℂ)(r:ℝ):ForceBudget n:=
  fun X U=>actualPaperNativeMold432 n ((actualPaperNativePhysicalForceComplex432 c b z r X U).re)
def actualPaperNativePhysicalForceIm432(c:Clip)(b:BudgetPoint)(z:ℂ)(r:ℝ):ForceBudget n:=
  fun X U=>actualPaperNativeMold432 n ((actualPaperNativePhysicalForceComplex432 c b z r X U).im)
def actualPaperNativePhysicalSmoothStart432(c:Clip)(b:BudgetPoint)(r:ℝ)(z:ℂ):Pair (Corr n):=
  ((actualPaperNativePhysicalRegular432 c z.re,actualPaperNativePhysicalForceRe432 c b z r),
   (actualPaperNativePhysicalRegular432 c z.im,actualPaperNativePhysicalForceIm432 c b z r))
theorem actualPaperNativeRegularLinear432(c:Clip)(β:ℝ)(X:Hub n)(U:Pane n):
    actualPaperNativePhysicalRegular432 c β X U=β • actualPaperNativePhysicalRegular432 c 1 X U:=by
  unfold actualPaperNativePhysicalRegular432
  have he:actualPaperNativeRootedScalar432 c β X U=β*actualPaperNativeRootedScalar432 c 1 X U:=by
    unfold actualPaperNativeRootedScalar432
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl;intro p _
    by_cases h:touched p=X.val.2 <;> simp [h,actualPaperNativeResidualCoeff432] <;> ring
  rw [he]
  exact (actualPaperNativeMold432 n).map_smul β _
theorem actualPaperNativePhysicalForceHolo432(c:Clip)(b:BudgetPoint)(r:ℝ)(X:Force n)(U:Orbit n):
    Differentiable ℂ (fun z=>actualPaperNativePhysicalForceComplex432 c b z r X U):=by
  unfold actualPaperNativePhysicalForceComplex432
  by_cases h:Spark (pad b) X.val.2∧X.val.1.val.2=region b X.val.2
  · simp only [h,if_true]
    exact (actualPaperNativeFrozenComplexHolo432 c b r X.val.2 U.1).div_const _
  · simp [h]
/-- Actual native HoloCorr on the same external holomorphic coupling curve. -/
theorem actualPaperNativePhysicalStartHolo432(c:Clip)(b:BudgetPoint)(r:ℝ)(S:Set ℂ)(f:ℂ→ℂ)
    (hS:IsOpen S)(hf:DifferentiableOn ℂ f S):
    HoloCorr S (actualPaperNativePhysicalSmoothStart432 (n:=n) c b r ∘ f):=by
  constructor
  · intro i v
    change DifferentiableOn ℂ (fun z=>
      actualPaperNativeRootedScalar432 c (f z).re i v • (1:Cipher n)+
      Complex.I • (actualPaperNativeRootedScalar432 c (f z).im i v • (1:Cipher n))) S ∧
      DifferentiableOn ℂ (fun z=>
        actualPaperNativeRootedScalar432 c (f (starRingEnd ℂ z)).re i v • (1:Cipher n)-
        Complex.I • (actualPaperNativeRootedScalar432 c (f (starRingEnd ℂ z)).im i v • (1:Cipher n)))
        ((starRingEnd ℂ) ⁻¹' S)
    exact actualPaperNativeRootedRegularHolo432 c i v (1:Cipher n) S f hS hf
  · intro i v
    change DifferentiableOn ℂ (fun z=>
      (actualPaperNativeRootedForceComplex432 c b (f z) r i v.1).re • (1:Cipher n)+
      Complex.I • ((actualPaperNativeRootedForceComplex432 c b (f z) r i v.1).im • (1:Cipher n))) S ∧
      DifferentiableOn ℂ (fun z=>
        (actualPaperNativeRootedForceComplex432 c b (f (starRingEnd ℂ z)) r i v.1).re • (1:Cipher n)-
        Complex.I • ((actualPaperNativeRootedForceComplex432 c b (f (starRingEnd ℂ z)) r i v.1).im • (1:Cipher n)))
        ((starRingEnd ℂ) ⁻¹' S)
    exact actualPaperNativeRootedForcePairHolo432 c b r i v.1 (1:Cipher n) S f hS hf
/-- Imaginary arrays exactly zero when actual coupling is real; no Fock
phase put into the scalar force coefficient. -/
theorem actualPaperNativePhysicalStartReal432(c:Clip)(b:BudgetPoint)(r:ℝ)(z:ℂ)(hz:z.im=0):
    (actualPaperNativePhysicalSmoothStart432 (n:=n) c b r z).2=0:=by
  apply Prod.ext
  · funext X U
    change actualPaperNativePhysicalRegular432 c z.im X U=0
    rw [actualPaperNativeRegularLinear432,hz,zero_smul]
  · funext X U
    have he:z=(z.re:ℂ):=by apply Complex.ext <;> simp [hz]
    unfold actualPaperNativePhysicalSmoothStart432 actualPaperNativePhysicalForceIm432 actualPaperNativePhysicalForceComplex432
    dsimp only
    split_ifs
    · rw [he,actualPaperNativeFrozenComplexReal432]
      simp
    · simp
/-- Real external coupling uses exactly the same literal physical Locus
regular and rooted force arrays as the actual finite board/denZ. -/
theorem actualPaperNativePhysicalStartLocusReal432(c:Clip)(b:BudgetPoint)(r β:ℝ):
    (actualPaperNativePhysicalSmoothStart432 (n:=n) c b r (β:ℂ)).1=
      (actualPaperNativeLocusRegArray432 c β,actualPaperNativeRootedRealForceArray432 c b β r):=by
  apply Prod.ext
  · rfl
  · funext X U
    change actualPaperNativeMold432 n
      ((actualPaperNativeRootedForceComplex432 c b (β:ℂ) r X U.1).re)=
      actualPaperNativeMold432 n (actualPaperNativeRootedForceValue432 c b β r X U.1)
    rw [actualPaperNativeRootedForceReal432,Complex.ofReal_re]
end
end Paper.NativeStartupPrefix432
#print axioms Paper.NativeStartupPrefix432.actualPaperNativeRegularLinear432
#print axioms Paper.NativeStartupPrefix432.actualPaperNativePhysicalForceHolo432
#print axioms Paper.NativeStartupPrefix432.actualPaperNativePhysicalStartHolo432
#print axioms Paper.NativeStartupPrefix432.actualPaperNativePhysicalStartReal432
#print axioms Paper.NativeStartupPrefix432.actualPaperNativePhysicalStartLocusReal432
