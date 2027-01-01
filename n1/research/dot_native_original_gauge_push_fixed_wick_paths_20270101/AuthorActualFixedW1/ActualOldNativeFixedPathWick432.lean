import OriginalActualCompletePathMatrix948
import OriginalActualCompleteThreeListPrice948
import OriginalActualGeneratedComponentIntegrated851

/-! Exact native finite chronological Wick source bridge. The physical
PathMatrix shape, paths and weights (including occurrence multiplicity)
are fixed; only coefficients on the same held variable may change.
No new independent coefficient bank or final marked output.
Actual old physical fixed-shape source supplier required separately. -/
namespace XuGap.ActualGeneratedComponentIntegrated851
open OriginalActualCompletePathMatrix948
  ActualWickGeneratedBase851 ActualWickPhysicalKey851
open scoped BigOperators
noncomputable section
local instance (p:Prop):Decidable p:=Classical.propDecidable p
structure ActualOldNativeHeldPathFamily432 (Z R S:Type) where
  shape:PathMatrix R S
  coeff:Z→∀i j,shape.Path i j→ℂ

def ActualOldNativeHeldPathFamily432.at {Z R S:Type}(A:ActualOldNativeHeldPathFamily432 Z R S)(z:Z):PathMatrix R S:=
  {A.shape with coef:=A.coeff z}

variable {Z SK Out:Type}[Fintype SK][Fintype Out][LinearOrder Out]
variable {n:ℕ}(key:Fin n↪SK)
variable (O:ActualOldNativeHeldPathFamily432 Z SK Out)
variable (C:ActualOldNativeHeldPathFamily432 Z SK SK)
abbrev ActualOldNativeOpenOccurrence432 (i:Fin n):Type:=Σ o:Out,O.shape.Path (key i) o
abbrev ActualOldNativePairOccurrence432(i:Fin n)(j:SK):Type:=C.shape.Path (key i) j
local instance (i:Fin n):Fintype (ActualOldNativeOpenOccurrence432 key O i):=by
  letI:∀o:Out,Fintype (O.shape.Path (key i) o):=fun o=>O.shape.finite (key i) o
  infer_instance
local instance (i:Fin n)(j:SK):Fintype (ActualOldNativePairOccurrence432 key C i j):=C.shape.finite (key i) j

def actualOldNativeFixedPathWick432(out:Finset Out)(h:ℝ)(scalar:Z→ℂ):
    ActualWickValues (Z:=Z) (Out:=Out) (O:=ActualOldNativeOpenOccurrence432 key O)
      (PT:=ActualOldNativePairOccurrence432 key C):=
  {key:=key,openCoeff:=fun z i p=>O.coeff z (key i) p.1 p.2,
   pairCoeff:=fun z i j p=>C.coeff z (key i) j p,
   target:=fun _ p=>p.1,out:=out,h:=h,scalar:=scalar}

def actualOldNativeOpenPathPrice432(z:Z)(i:Fin n)(p:ActualOldNativeOpenOccurrence432 key O i):ℝ:=
  ‖O.coeff z (key i) p.1 p.2‖*O.shape.weight (key i) p.1 p.2

def actualOldNativePairPathPrice432(z:Z)(i:Fin n)(j:SK)(p:ActualOldNativePairOccurrence432 key C i j):ℝ:=
  ‖C.coeff z (key i) j p‖*C.shape.weight (key i) j p

theorem actualOldNativeOpenPathPriceSum432(z:Z)(i:Fin n):
    (∑p:ActualOldNativeOpenOccurrence432 key O i,actualOldNativeOpenPathPrice432 key O z i p)=
      ∑j:Out,absPrice (O.at z) (key i) j:=by
  letI:∀o:Out,Fintype (O.shape.Path (key i) o):=fun o=>O.shape.finite (key i) o
  change (∑p:Σo:Out,O.shape.Path (key i) o,
    ‖O.coeff z (key i) p.1 p.2‖*O.shape.weight (key i) p.1 p.2)=_
  rw [Fintype.sum_sigma]
  rfl

theorem actualOldNativePairPathPriceSum432(z:Z)(i:Fin n):
    (∑ j:SK,∑p:ActualOldNativePairOccurrence432 key C i j,
      actualOldNativePairPathPrice432 key C z i j p)=∑j:SK,absPrice (C.at z) (key i) j:=rfl

/-- Exact original W1 receiver using full physical target key sums, not
a row bound only over occupied partners. Same scalar/rare guard retained
once, and literal chronological ordered Wick pairing. -/
theorem actualOldNativeFixedPathWickRead432(out:Finset Out)(h:ℝ)(scalar:Z→ℂ)(rare:Z→Prop)(z:Z):
    actualClippedWickValue (actualOldNativeFixedPathWick432 key O C out h scalar) rare z=
      if rare z then scalar z*originalActualBaseRead
        (fun i (p:ActualOldNativeOpenOccurrence432 key O i)=>O.coeff z (key i) p.1 p.2)
        (fun i j (p:ActualOldNativePairOccurrence432 key C i (key j))=>C.coeff z (key i) (key j) p)
        (fun _ p=>p.1) h out else 0:=by
  classical
  rfl

theorem actualOldNativeFixedPathWickBound432(out:Finset Out)(h:ℝ)(scalar:Z→ℂ)(rare:Z→Prop)(z:Z)
    (s b scalarCap:ℝ)(hh:0<h)(hb:0<b)(hs:0≤scalarCap)(hS:0≤s)
    (hO:PathRow (O.at z) s)(hC:PathRow (C.at z) b)
    (hOw:∀i j p,1≤O.shape.weight i j p)(hCw:∀i j p,1≤C.shape.weight i j p)
    (hscalar:‖scalar z‖≤scalarCap):
    ‖actualClippedWickValue (actualOldNativeFixedPathWick432 key O C out h scalar) rare z‖≤
      scalarCap*(s+2*(Real.sqrt b/h))^n:=by
  apply actualClippedWickBound _ rare z (actualOldNativeOpenPathPrice432 key O z)
    (actualOldNativePairPathPrice432 key C z) s b scalarCap hh hb hs hS
  · intro i p
    exact le_mul_of_one_le_right (norm_nonneg _) (hOw (key i) p.1 p.2)
  · intro i j p
    exact le_mul_of_one_le_right (norm_nonneg _) (hCw (key i) j p)
  · intro i
    rw [actualOldNativeOpenPathPriceSum432]
    exact hO (key i)
  · intro i
    rw [actualOldNativePairPathPriceSum432]
    exact hC (key i)
  · exact hscalar
end
end XuGap.ActualGeneratedComponentIntegrated851
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualOldNativeFixedPathWick432
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualOldNativeOpenPathPriceSum432
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualOldNativePairPathPriceSum432
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualOldNativeFixedPathWickRead432
#print axioms XuGap.ActualGeneratedComponentIntegrated851.actualOldNativeFixedPathWickBound432
