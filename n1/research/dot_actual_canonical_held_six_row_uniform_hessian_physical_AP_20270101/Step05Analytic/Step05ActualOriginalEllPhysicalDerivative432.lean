import Step05ActualOriginalEllUniformPhysicalSeries432
import Step05ActualOriginalScalarSeriesDerivative432
import Step05ActualOriginalEllCoefficientMass432

/-! True native physical ell row derivative in the original same
unmasked fine-row chart. Uniform old literal weighted cover pays
absolute Taylor coefficient mass and convergence radius; the
actual derivatives now match the earlier direct P3/P4 E_k source.
No formal substitution of an independent coefficient row. -/
noncomputable section
set_option autoImplicit false
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix.Norms.L2Operator NNReal ENNReal

variable (N:ℕ+)
local instance : NeZero N.val:=⟨N.ne_zero⟩

theorem rawTopOriginalUniformEllCoefficientMass432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (A:RawTopPhysicalPotential432 N.val)(e:Site N.val×HistTwo×Fin 3)(B r:ℝ)(hB:0≤B)(hr:0≤r)
    (hBound:∀l,‖rawTopPhysicalStoredMatrix432 A l‖≤B)
    (hu:2*r*B≤actualOldHistUniformContourWidth432 J κmin row/4):
    Summable (fun k=>‖rawTopOrdinaryPhysicalFineTaylorE432 N steps row A e k‖*r^k):=by
  let u:=actualOldHistUniformContourWidth432 J κmin row/4
  let I:=HistTwo×LiftVector
  let p:=fun z:I=>canonicalRoute z.2
  let i:=fun z:I=>orderedFaceAxis z.1 0
  let j:=fun z:I=>orderedFaceAxis z.1 1
  let c:=fun z:I=>rawTopOriginalEllCoeff432 steps row z.2 e.2.1 z.1
  have hc (q:HistTwo):Summable (fun z:LiftVector=>
      |rawTopOriginalEllCoeff432 steps row z e.2.1 q| *Real.exp (u*(canonicalRoute z).length)):=by
    have h:=(actualOldUniformEllWeightedCover432 J steps hA hJ κmin hmin hκ row hRow e.2.1 q).2.1
    simpa [u,rawTopOriginalLiteralEllCoeffEq432,canonicalRoute_length,actualOrdinaryEllCoverLength432,mul_comm] using h
  have hs:Summable (fun z:I=>|c z| *Real.exp (u*(p z).length)):=by
    apply (summable_prod_of_nonneg (fun z:I=>mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)).mpr
    exact ⟨hc,(hasSum_fintype _).summable⟩
  have ha:=rawTopPhysicalEllLeafAbsolute432 A e.1 p i j c e.2.2 B u r hB hBound
    (by simpa [abs_of_nonneg hr,u] using hu) hs
  exact rawTopOriginalFinitePlaneCoefficientMass432
    (fun q z=>rawTopOriginalEllCoeff432 steps row z e.2.1 q)
    (fun q z k=>rawTopPhysicalCovFaceCoeff432 A e.1 (canonicalRoute z)
       (orderedFaceAxis q 0) (orderedFaceAxis q 1) k e.2.2) r hr ha

theorem rawTopOriginalUniformEllPhysicalDerivative432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (A:RawTopPhysicalPotential432 N.val)(e:Site N.val×HistTwo×Fin 3)(B:ℝ)(r:NNReal)(hB:0≤B)(hr:0<r)
    (hBound:∀l,‖rawTopPhysicalStoredMatrix432 A l‖≤B)
    (hu:2*(r:ℝ)*B≤actualOldHistUniformContourWidth432 J κmin row/4)(k:ℕ):
    iteratedFDeriv ℝ k (rawTopOriginalActualEllValue432 N steps row A e) 0 (fun _=>1)/
      (Nat.factorial k:ℝ)=rawTopOrdinaryPhysicalFineTaylorE432 N steps row A e k:=by
  apply rawTopOriginalPhysicalScalarDerivative432 _ _ r hr
  · exact rawTopOriginalUniformEllCoefficientMass432 N J steps hA hJ κmin hmin hκ row hRow
      A e B (r:ℝ) hB r.coe_nonneg hBound hu
  · intro w hw
    have hwr : |w|≤(r:ℝ):=by
      rw [mem_eball_zero_iff] at hw
      exact le_of_lt (by exact_mod_cast hw)
    exact rawTopOriginalUniformEllPhysicalSeries432 N J steps hA hJ κmin hmin hκ row hRow
      A e B w hB hBound
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hwr (by norm_num)) hB).trans hu)

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopOriginalUniformEllCoefficientMass432
#print axioms Step17Source.Occupied.Marked.rawTopOriginalUniformEllPhysicalDerivative432
