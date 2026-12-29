import XuGap.OriginalU10ShortValidRead851
import XuGap.ActualOriginalShortOddReadLimit
import XuGap.ActualCommonRNTrueSlabOddGrade
noncomputable section
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace
namespace XuGap.NativeSchwartz
variable {H V W ι Λ:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 [AddCommGroup V] [Module ℂ V]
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
 (hO:∀ n A,MeasurableSet A→Commute (p A) (O n))
 (e g:ℕ→ℕ) (he:∀ n,w (e n)=O n F.vacuum)
 (hGrade:∀ n,F.grade.sign*O n= -(O n*F.grade.sign))
 (hg:∀ i,w (g i)=F.grade.sign (w i))
 (scale:ℕ→ℝ)(hscale:∀ q,0≤scale q)
 (R:V→ₗ[ℂ]H) (hRawDense:Dense (↑(LinearMap.range R):Set H))
 (A C:ℕ→Module.End ℂ V) (heat:ℝ→Module.End ℂ V)
 (hRead:∀ q u v,⟪R u,O q (R v)⟫_ℂ=⟪R u,R (A q v)⟫_ℂ)
 (hAdj:∀ q u v,⟪R (A q u),R v⟫_ℂ=⟪R u,R (C q v)⟫_ℂ)
 (hHeat:∀ t:ℝ,0≤t→∀ v:V,S.read (actualPhysicalHeatSymbol t) (R v)=R (heat t v))
 (unit:V) (hVac:R unit=F.vacuum)
 (ε:ℝ) (normAtom:ℕ→OriginalU10ShortAtom851→W) (ω:List W→ℂ)
 (hTwoGram:∀ q,⟪R (A q unit),R (A q unit)⟫_ℂ=ω (originalU10ShortTwoWord851.map (normAtom q)))
 (hFourGram:∀ q T:ℕ,⟪R (heat ((T:ℝ)*scale q) (C q (A q unit))),
    R (heat ((T:ℝ)*scale q) (C q (A q unit)))⟫_ℂ=
      ω ((originalU10ShortFourWord851 ε (T:ℝ)).map (normAtom q)))
 (free:List OriginalU10ShortAtom851→ℂ)
 (r0 r1 r2 r3:ℕ→ℝ)
 (h0:Tendsto r0 atTop (𝓝 0)) (h1:Tendsto r1 atTop (𝓝 0))
 (h2:Tendsto r2 atTop (𝓝 0)) (h3:Tendsto r3 atTop (𝓝 0))
 (hTwo:∀ᶠ q in atTop,‖ω (originalU10ShortTwoWord851.map (normAtom q))-free originalU10ShortTwoWord851‖≤r0 q+r1 q+r2 q+r3 q)
 (rF0 rF1 rF2 rF3:ℕ→ℕ→ℝ)
 (hF0:∀ T,Tendsto (rF0 T) atTop (𝓝 0)) (hF1:∀ T,Tendsto (rF1 T) atTop (𝓝 0))
 (hF2:∀ T,Tendsto (rF2 T) atTop (𝓝 0)) (hF3:∀ T,Tendsto (rF3 T) atTop (𝓝 0))
 (hFour:∀ T:ℕ,∃ R:ℝ,∀ᶠ q in atTop,
   ‖ω ((originalU10ShortFourWord851 ε (T:ℝ)).map (normAtom q))-free (originalU10ShortFourWord851 ε (T:ℝ))‖≤
   rF0 T q+(rF1 T q+rF2 T q+rF3 T q)+3*((rF1 T q+rF2 T q+rF3 T q)*(2*R+(rF1 T q+rF2 T q+rF3 T q))))
 (hc:0<(free originalU10ShortTwoWord851).re)
 (hfree:Tendsto (fun T:ℕ=>(free (originalU10ShortFourWord851 ε (T:ℝ))).re)
    atTop (𝓝 (((free originalU10ShortTwoWord851).re)^2)))
include hDense hGround hTrans hP hO he hscale hGrade hg hRawDense hRead hAdj hHeat
 hVac hTwoGram hFourGram h0 h1 h2 h3 hTwo hF0 hF1 hF2 hF3 hFour hc hfree in
set_option maxHeartbeats 1500000 in
/-- From the literal original normalized Short word read and the same
positive free profile limit, the selected odd state is nonzero almost
everywhere on the constructed common center. No independent variance,
mean, four-field limit or selected odd vector is postulated. -/
theorem actualOriginalShortOddSelectedValid_ae:
    ∀ᵐ l ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w l,
      let G:=fun i j=>actualCommonCentralRNGram p P (w i) (w j) l
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      letI:=actualGramFiber_complete G h.1 h.2
      ∀ T:actualGramFiber G h.1 h.2→L[ℂ]actualGramFiber G h.1 h.2,
      (∀ i,T (actualGramFiberBasis G h.1 h.2 i)=actualGramFiberBasis G h.1 h.2 (g i))→
      ∃ v:actualGramFiber G h.1 h.2,v≠0∧T v= -v:=by
  have hm:Tendsto (fun q=>‖O q F.vacuum‖^2) atTop (𝓝 (free originalU10ShortTwoWord851).re):=by
    simp_rw [originalU10ShortValidTwoRead851 R hRawDense (F.vacuum:H) unit hVac O A hRead normAtom ω hTwoGram]
    exact Complex.continuous_re.continuousAt.tendsto.comp
      (actualOriginalShortOddTwo_tendsto r0 r1 r2 r3 h0 h1 h2 h3 _ _ hTwo)
  have hh(T:ℕ):Tendsto (fun q=>‖S.read (actualPhysicalHeatSymbol ((T:ℝ)*scale q))
      (ContinuousLinearMap.adjoint (O q) (O q F.vacuum))‖^2) atTop (𝓝 (free (originalU10ShortFourWord851 ε (T:ℝ))).re):=by
    simp_rw [originalU10ShortValidFourRead851 S R hRawDense (F.vacuum:H) unit hVac O A C hRead hAdj heat hHeat scale hscale ε normAtom ω hFourGram]
    obtain ⟨R0,hR0⟩:=hFour T
    exact Complex.continuous_re.continuousAt.tendsto.comp
      (actualOriginalShortOddFour_tendsto (rF0 T) (rF1 T) (rF2 T) (rF3 T) (hF0 T) (hF1 T) (hF2 T) (hF3 T) _ _ R0 hR0)
  exact actualRNTrueSlabOddGrade_ae p P hDense hGround hTrans hP w O hO e g he hGrade hg scale hscale _ hc _ hm hh hfree
#print axioms actualOriginalShortOddSelectedValid_ae
end XuGap.NativeSchwartz
