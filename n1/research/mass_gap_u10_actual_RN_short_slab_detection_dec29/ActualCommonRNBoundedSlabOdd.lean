import XuGap.ActualCommonRNBoundedSlabHeat
import XuGap.ActualCommonRNOddRoster
noncomputable section
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {S:JointSpectrum H} {F:ContinuumFields S.resolution ι}
  [MeasurableSpace Λ] (p:Set Λ→H→L[ℂ]H) (P:ActualCentralPVM (F:=F) p)
  (hDense:Dense (↑(F.generated.map S.resolution.smooth.subtype):Set H))
  (hGround:S.cut 0 F.vacuum=F.vacuum)
  (hTrans:∀ i (f:SpaceTest),HasCompactSupport (⇑f:Momentum→ℂ)→
    ∀ y:Momentum,∀ v:S.resolution.smooth,
      S.translate y ((F.smear i f).act v)=
        (F.smear i (actualTestShift y f)).act (S.translate y v))
  (hP:ActualCentralPVMCyclicSimple (F:=F) p)
  (w:ℕ→H) (O:ℕ→H→L[ℂ]H)
  (hO:∀ n B,MeasurableSet B→Commute (p B) (O n))
  (e:ℕ→ℕ) (he:∀ n,w (e n)=O n F.vacuum)
  (scale:ℕ→ℝ) (hscale:∀ n,0≤scale n)

include hDense hGround hTrans hP hO he hscale in
/-- Literal positive-time slab source in Sectors Eq14: the true mean,
fixed-T four-field Short read under actual spectral heat, and free
vacuum long-time limit imply nonzero actual RN roster vector a.e.
There is no compact real-time word substitution or postulated odd state. -/
theorem actualRNBoundedSlabOdd_nonzero (c:ℝ) (hc:0<c) (limit:ℕ→ℝ)
    (hmean:Tendsto (fun n=>‖O n F.vacuum‖^2) atTop (𝓝 c))
    (hheat:∀ T:ℕ,Tendsto (fun n=>‖S.read (actualPhysicalHeatSymbol ((T:ℝ)*scale n))
      (ContinuousLinearMap.adjoint (O n) (O n F.vacuum))‖^2) atTop (𝓝 (limit T)))
    (hfree:Tendsto limit atTop (𝓝 (c^2))):
    ∀ᵐ x ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w x,
      let G:=fun i j=>actualCommonCentralRNGram p P (w i) (w j) x
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      ∃ n,actualGramFiberBasis G h.1 h.2 (e n)≠0:=by
  let Y:=fun n=>ContinuousLinearMap.adjoint (O n) (O n F.vacuum)
  let V:=fun n=>‖S.cut 0 (Y n)-(c:ℂ)•(F.vacuum:H)‖^2
  have hlim:Tendsto V atTop (𝓝 0):=by
    apply actualSlabShortScalarLimit V (fun n=>‖O n F.vacuum‖^2)
      (fun T n=>‖S.read (actualPhysicalHeatSymbol ((T:ℝ)*scale n)) (Y n)‖^2)
      limit c (fun _=>sq_nonneg _) ?_ hmean hheat hfree
    intro T n
    dsimp only [V,Y]
    rw [actualSlabShortVarianceIdentity hGround]
    have h:=actualPhysicalHeat_cut_norm S ((T:ℝ)*scale n)
      (mul_nonneg (Nat.cast_nonneg T) (hscale n)) (Y n)
    have hh:=pow_le_pow_left₀ (norm_nonneg _) h 2
    dsimp [Y] at hh
    linarith only [hh]
  have hdiag:=ae_all_iff.2 (fun n=>actualCommonRNGram_diagonal p P hDense hGround hTrans (w (e n)))
  filter_upwards [actualRNSlabVariance_nonzeroAE p P hDense hGround hTrans hP O hO c hc hlim,hdiag] with x hx hd
  intro h
  dsimp only
  let G:=fun i j=>actualCommonCentralRNGram p P (w i) (w j) x
  letI:=actualGramFiberNorm G h.1 h.2
  letI:=actualGramFiberInner G h.1 h.2
  obtain ⟨n,hn⟩:=hx
  refine ⟨n,?_⟩
  intro hz
  have hh:=actualGramFiberBasis_read (fun i j=>actualCommonCentralRNGram p P (w i) (w j) x) h.1 h.2 (e n) (e n)
  rw [hz] at hh
  change ⟪(0:actualGramFiber G h.1 h.2),0⟫_ℂ=G (e n) (e n) at hh
  rw [inner_zero_left] at hh
  change 0=actualCommonCentralRNGram p P (w (e n)) (w (e n)) x at hh
  have hD:=hd n
  change actualCommonCentralRNGram p P (w (e n)) (w (e n)) x=(actualCommonCentralRN p P (w (e n)) x:ℂ) at hD
  rw [←hh,he n] at hD
  exact hn (Complex.ofReal_eq_zero.mp hD.symm)

#print axioms XuGap.actualRNBoundedSlabOdd_nonzero
end XuGap
