import Step05ActualNativeRadialEllDerivative432

/-! Actual fixed-order coefficient of the physical weighted ell
leaf is absolutely summable for arbitrary finite physical input.
There is no bounded-field callback: a finite sum of stored-link
matrix norms chooses B and a positive radius before extracting the
literal numbered order. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open XuGap.ActualNativeCanonicalLiftPath851 XuGap.ActualFiniteSU2OverlapU01
  XuGap.ActualPhysicalFlatSymbolEntry851 XuGap.ActualNativeSignedRootedPredictor851
open scoped BigOperators Matrix.Norms.L2Operator
variable (N:ℕ+)
local instance ellFixedCoeffN : NeZero N.val:=⟨N.ne_zero⟩

theorem rawTopNativeEllFixedCoeffAbs432
    (J:ℕ)(steps:List ActualOrdinaryHistoryStep)(hA:ActualHistUniformAdmission432 J steps)
    (hJ:1≤J)(κmin:ℝ)(hmin:0<κmin)(hκ:∀s∈steps,κmin≤s.κ)
    (row:ActualOrdinaryRowConstants)(hRow:ActualOldHistUniformRowChoice432 J κmin row)
    (A:RawTopPhysicalPotential432 N.val)(e:Site N.val×HistTwo×Fin 3)(q:HistTwo)(k:ℕ):
    Summable (fun z:LiftVector=>|rawTopOriginalEllCoeff432 steps row z e.2.1 q*
      rawTopPhysicalCovFaceCoeff432 A e.1 (canonicalRoute z) (orderedFaceAxis q 0) (orderedFaceAxis q 1) k e.2.2|):=by
  let u:=actualOldHistUniformContourWidth432 J κmin row/4
  let B:=1+∑l:Link N.val,‖rawTopPhysicalStoredMatrix432 A l‖
  have hB:0<B:=by dsimp [B];positivity
  have hBound(l:Link N.val):‖rawTopPhysicalStoredMatrix432 A l‖≤B:=by
    have h:=Finset.single_le_sum (s:=(Finset.univ:Finset (Link N.val)))
      (f:=fun l=>‖rawTopPhysicalStoredMatrix432 A l‖) (fun l _=>norm_nonneg _) (Finset.mem_univ l)
    dsimp [B]
    linarith
  have hu:0<u:=by
    dsimp [u]
    exact div_pos (actualOldDiagonalHistoryUniformContourAnalyticSafe432 J steps hA hJ κmin hmin hκ row hRow 0).1 (by norm_num)
  let w:=u/(4*B)
  have hw:0<w:=div_pos hu (by positivity)
  have hwB:2*|w| *B≤u:=by
    rw [abs_of_pos hw]
    dsimp [w]
    have he:2*(u/(4*B))*B=u/2:=by field_simp;ring
    rw [he]
    linarith
  let c:=fun z:LiftVector=>rawTopOriginalEllCoeff432 steps row z e.2.1 q
  have hc:Summable (fun z:LiftVector=>|c z| *Real.exp (u*(canonicalRoute z).length)):=by
    have h:=(actualOldUniformEllWeightedCover432 J steps hA hJ κmin hmin hκ row hRow e.2.1 q).2.1
    simpa [u,c,rawTopOriginalLiteralEllCoeffEq432,canonicalRoute_length,actualOrdinaryEllCoverLength432,mul_comm] using h
  have h:=rawTopPhysicalEllLeafAbsolute432 A e.1 canonicalRoute
    (fun _=>orderedFaceAxis q 0) (fun _=>orderedFaceAxis q 1) c e.2.2 B u w hB.le hBound hwB hc
  have hs:=h.comp_injective (i:=fun z:LiftVector=>(z,k)) (fun _ _ h=>congrArg Prod.fst h)
  have hh:Summable (fun z:LiftVector=>w^k*|c z*rawTopPhysicalCovFaceCoeff432 A e.1 (canonicalRoute z)
     (orderedFaceAxis q 0) (orderedFaceAxis q 1) k e.2.2|):=by
    have he:(fun z:LiftVector=>w^k*|c z*rawTopPhysicalCovFaceCoeff432 A e.1 (canonicalRoute z)
        (orderedFaceAxis q 0) (orderedFaceAxis q 1) k e.2.2|)=
        (fun z:LiftVector=>‖c z*w^k*rawTopPhysicalCovFaceCoeff432 A e.1 (canonicalRoute z)
          (orderedFaceAxis q 0) (orderedFaceAxis q 1) k e.2.2‖):=by
      funext z
      simp [Real.norm_eq_abs,abs_mul,abs_pow,abs_of_pos hw]
      ring
    rw [he]
    exact hs
  have ht:=hh.mul_left (w^k)⁻¹
  have he:(fun z:LiftVector=>(w^k)⁻¹*(w^k*|c z*rawTopPhysicalCovFaceCoeff432 A e.1 (canonicalRoute z)
        (orderedFaceAxis q 0) (orderedFaceAxis q 1) k e.2.2|))=
      (fun z:LiftVector=>|c z*rawTopPhysicalCovFaceCoeff432 A e.1 (canonicalRoute z)
        (orderedFaceAxis q 0) (orderedFaceAxis q 1) k e.2.2|):=by
    funext z
    rw [←mul_assoc,inv_mul_cancel₀ (pow_ne_zero _ hw.ne'),one_mul]
  rw [he] at ht
  exact ht

end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.rawTopNativeEllFixedCoeffAbs432
