import XuGap.ActualCommonRNOddFiberAE
noncomputable section
open Set MeasureTheory Filter Topology
open scoped InnerProductSpace ComplexConjugate ENNReal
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
  (w:ℕ→H) (l:ℕ→List (ActualGroundAtom F)) (e:ℕ→ℕ)
  (he:∀ n,w (e n)=actualGroundAtomColumn (l n) F.vacuum)

include hDense hGround hTrans hP he in
/-- On the canonical constructed actual RN Gram fibers, the countable
original compact word roster supplies a nonzero vector almost everywhere
when the physical original two/four-word variance tends to zero.
For the one odd Short label family the roster vector is odd by actual
grade decomposition. No independently postulated nonzero state. -/
theorem actualRNOddRoster_nonzero (c:ℝ) (hc:0<c)
    (hlim:Tendsto (fun n=>‖actualGroundAtomCorner ((l n).reverse.map ActualGroundAtom.back++l n) F.vacuum-
      (c:ℂ)•(F.vacuum:H)‖^2) atTop (𝓝 0)):
    ∀ᵐ x ∂actualCommonCenterMeasure p P,
      ∀ h:ActualRNGramGood p P w x,
      let G:=fun i j=>actualCommonCentralRNGram p P (w i) (w j) x
      letI:=actualGramFiberNorm G h.1 h.2
      letI:=actualGramFiberInner G h.1 h.2
      ∃ n,actualGramFiberBasis G h.1 h.2 (e n)≠0:=by
  have hdiag:=ae_all_iff.2 (fun n=>actualCommonRNGram_diagonal p P hDense hGround hTrans (w (e n)))
  filter_upwards [actualRNWordVariance_nonzeroAE p P hDense hGround hTrans hP l c hc hlim,hdiag] with x hx hd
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

#print axioms XuGap.actualRNOddRoster_nonzero
end XuGap
