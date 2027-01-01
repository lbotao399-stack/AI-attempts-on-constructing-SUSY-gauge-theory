import ActualOldE2ForceTruePlaquetteRotorGeometry432

/-! Actual one true positive incident stored rotor directly
produces the concrete original Wilson carrier protected
weight. The true sign/prefix from the preceding literal
native geometry, and actual rotor sine/cos trace identity,
remove the independent local hTrace premise.
Source-only; no hard predicate derivative. -/
namespace XuGap.ActualMicroscopicRowsU01
open XuGap.ActualFiniteSU2OverlapU01 XuGap.Measured
open XuGap.ActualNativeCollarCompensatedStartup
open XuGap.ActualU1AdjointAlgebraU01
open scoped BigOperators Matrix Matrix.L2OpNorm
noncomputable section
variable {n:ℕ}[NeZero n]

def actualOldPlaquetteGenerator432(U:Config n)(p:OldPlaquetteIndex n)
    (i:Fin 4)(a:Fin 3):Mat2:=
  let B:=fundamental (actualOldPlaquetteRotorPrefix432 U p i)
  if actualOldPlaquetteReadPositive432 i then B*colorBasis a*star B
  else -(B*colorBasis a*star B)

theorem actualOldPlaquetteGeneratorNormTrace432(U:Config n)(p:OldPlaquetteIndex n)
    (i:Fin 4)(a:Fin 3):
    ‖actualOldPlaquetteGenerator432 U p i a‖≤1∧
      traceReal (actualOldPlaquetteGenerator432 U p i a)=0:=by
  let B:=fundamental (actualOldPlaquetteRotorPrefix432 U p i)
  have hB:‖B‖=1:=unitary_norm _ (fund_unitaryL _)
  have hC:‖B*colorBasis a*star B‖≤1:=by
    refine (norm_mul_le _ _).trans ?_
    rw [norm_star,hB,mul_one]
    simpa [hB,actualOldColorBasisOpNorm432] using norm_mul_le B (colorBasis a)
  have hT:traceReal (B*colorBasis a*star B)=0:=by
    unfold traceReal
    rw [Matrix.trace_mul_comm,←mul_assoc,fund_unitaryL,one_mul,colorBasis_trace]
    simp
  unfold actualOldPlaquetteGenerator432
  split
  · exact ⟨hC,hT⟩
  · simpa [traceReal,Matrix.trace_neg] using And.intro hC hT

/-- True finite trace on the actual same physical rotor orbit:
cos times original trace plus sin times the actual signed
prefix-conjugated color-generator trace. Thus no arbitrary
path Jacobian or chart correction is introduced. -/
theorem actualOldPlaquetteRotorTraceFormula432(hn:1<n)(U:Config n)(p:OldPlaquetteIndex n)
    (hp:p.2.1<p.2.2)(i:Fin 4)(a:Fin 3)(τ:ℝ):
    traceReal (plaquette ((colorRotation (actualOldPlaquetteStoredKey432 p i) a).flow.move τ U)
      p.1 p.2.1 p.2.2)=
      Real.cos τ*traceReal (plaquette U p.1 p.2.1 p.2.2)+
      Real.sin τ*traceReal (actualOldPlaquetteGenerator432 U p i a*
        plaquette U p.1 p.2.1 p.2.2):=by
  rw [actualOldPlaquetteRotorOrbit432 hn U p hp i a τ]
  unfold actualOldPlaquetteGenerator432 actualOldPlaquetteRotorSignedTime432 rotor
  split <;> simp [Real.cos_neg,Real.sin_neg,fund_unitaryR,mul_add,add_mul,mul_smul_comm,
    smul_mul_assoc,mul_assoc,traceReal,Matrix.trace_add,Matrix.trace_smul,
    Complex.add_re,Complex.mul_re] <;> ring

theorem actualOldPlaquetteRotorTraceDerivative432(hn:1<n)(U:Config n)(p:OldPlaquetteIndex n)
    (hp:p.2.1<p.2.2)(i:Fin 4)(a:Fin 3):
    HasDerivAt (fun τ:ℝ=>
      traceReal (plaquette ((colorRotation (actualOldPlaquetteStoredKey432 p i) a).flow.move τ U)
        p.1 p.2.1 p.2.2))
      (traceReal (actualOldPlaquetteGenerator432 U p i a*plaquette U p.1 p.2.1 p.2.2)) 0:=by
  simp_rw [actualOldPlaquetteRotorTraceFormula432 hn U p hp i a]
  simpa using (((Real.hasDerivAt_cos 0).mul_const _).add ((Real.hasDerivAt_sin 0).mul_const _))

variable {D:ActualOldStartupFlagGeometry432 (n:=n)}

/-- Literal true incident positive Wilson carrier price with
no independent trace derivative, same physical old rotor
and complete raw p. The true current regular chord receipt
is the only local geometric magnitude premise. -/
theorem actualOldWilsonPhysicalIncidentBound432
    (hn:1<n)(β t:ℝ)(ht:0≤t)(hz:0≤β+2*actualCollarSlope)
    (U:Config n)(e:Link n)(a:Fin 3)(p:OldPlaquetteIndex n)
    (hp:p∈actualOldPhysicalDensityHitRoster e)
    (hA:‖plaquette U p.1 p.2.1 p.2.2-1‖≤t):
    ‖actualOldForceCarrierLocal432 (D:=D) (colorRotation e a) β p U .wilson‖≤
      (β+2*actualCollarSlope)*t:=by
  obtain ⟨i,hi,_⟩:=actualOldPhysicalDensityHitUniquePosition432 hn e p hp
  have hpos: p.2.1<p.2.2:=(Finset.mem_filter.mp hp).2.1
  rw [←hi]
  exact actualOldWilsonCarrierProtectedBound432 _ β t ht hz U p hpos
    (actualOldPlaquetteGenerator432 U p i a) hA
    (actualOldPlaquetteGeneratorNormTrace432 U p i a).1
    (actualOldPlaquetteGeneratorNormTrace432 U p i a).2
    (actualOldPlaquetteRotorTraceDerivative432 hn U p hpos i a)

variable {x:Site n}{k:ℕ}

/-- Selected genuine positive p forward physical local h
source with exact actual Wilson ratio, nothing from K counted
here. Original z/β bounded once actual startup delay. -/
theorem actualOldWilsonForceForwardProtected432
    (hn:1<n)(β h t:ℝ)(hβ:0<β)(hh:0<h)(ht:0<t)
    (hz:0≤β+2*actualCollarSlope)(U:Config n)(α:Fin 2)
    (ν:Fin 4)(a:Fin 3)(b:Fin 2)(p:OldPlaquetteIndex n)
    (hp:p∈actualOldPhysicalDensityHitRoster (x,ν))
    (hA:‖plaquette U p.1 p.2.1 p.2.2-1‖≤t):
    h*‖actualOldCompleteRawMarkLocal432 (k:=k) β h t U α
      (.forceForward ν a b p hp (.wilson:ActualOldForceCarrier432 D p))‖≤
      (β+2*actualCollarSlope)/β:=by
  refine (actualOldForceForwardLocalWeightedBound432 β h t hβ hh ht U α ν a b p hp _
    ((β+2*actualCollarSlope)*t)
      (actualOldWilsonPhysicalIncidentBound432 hn β t ht.le hz U (x,ν) a p hp hA)).trans ?_
  field_simp [hβ.ne',ht.ne']

theorem actualOldWilsonForceBackwardProtected432
    (hn:1<n)(β h t:ℝ)(hβ:0<β)(hh:0<h)(ht:0<t)
    (hz:0≤β+2*actualCollarSlope)(U:Config n)(α:Fin 2)
    (ν:Fin 4)(a:Fin 3)(b:Fin 2)(c:Fin 3)(p:OldPlaquetteIndex n)
    (hp:p∈actualOldPhysicalDensityHitRoster (retreat x ν,ν))
    (hA:‖plaquette U p.1 p.2.1 p.2.2-1‖≤t):
    h*‖actualOldCompleteRawMarkLocal432 (k:=k) β h t U α
      (.forceBackward ν a b c p hp (.wilson:ActualOldForceCarrier432 D p))‖≤
      (β+2*actualCollarSlope)/β:=by
  refine (actualOldForceBackwardLocalWeightedBound432 β h t hβ hh ht U α ν a b c p hp _
    ((β+2*actualCollarSlope)*t)
      (actualOldWilsonPhysicalIncidentBound432 hn β t ht.le hz U (retreat x ν,ν) c p hp hA)).trans ?_
  field_simp [hβ.ne',ht.ne']

end
end XuGap.ActualMicroscopicRowsU01
