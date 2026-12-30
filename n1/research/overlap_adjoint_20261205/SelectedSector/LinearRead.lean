import SelectedSector.Links

/-! A linear identity of the original smooth operators can be transported
once their bounded full-output columns are read. No unbounded product
is assigned a value by the bounded operator homomorphism. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000

open NativeSchwartz
open scoped CompactlySupported
variable {H K W L : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution (Bool × W)}
    {M : Bool × W → OriginalU06HeatFamily851 S}
    {B : ℕ → H →L[ℂ] H} {v : ℕ → K} {r : ℕ → ℕ → ℕ}
    {hMem : ∀ f : C_c(FourMomentum,ℝ), S.read (actualCompactRealSymbol f) ∈ closure (range B)}
    {C : ActualRNClosureSpectrum S B v r hMem} {U : Raw C.spectrum W L}
    {hGen : IsTranslationGenerator S 0 (F.susy.P 0)}

def Lift (C : ActualRNClosureSpectrum S B v r hMem) (A : Module.End ℂ S.resolution.smooth)
    (D : Module.End ℂ C.spectrum.resolution.smooth) : Prop :=
  ∃ (X : ℕ → H →L[ℂ] H) (Y : ℕ → K →L[ℂ] K),
    (∀ j u, (A ⟨S.resolution.band j u,S.resolution.band_smooth j u⟩ : H) = X j u) ∧
    (∀ j, OriginalRNReadEq851 B C.R (X j) (Y j)) ∧
    ∀ u : C.spectrum.resolution.smooth,
      Tendsto (fun n => ∑ j ∈ Finset.range n, Y j u) atTop (𝓝 (D u : K))

variable {A A' : Module.End ℂ S.resolution.smooth}
    {D D' : Module.End ℂ C.spectrum.resolution.smooth}

theorem Lift.eq (h : Lift C A D) (k : Lift C A' D') (e : A = A') : D = D' := by
  subst A'
  obtain ⟨X,Y,hx,hr,hs⟩ := h
  obtain ⟨X',Y',hx',hr',hs'⟩ := k
  have ex : X = X' := funext fun j => ContinuousLinearMap.ext fun u => (hx j u).symm.trans (hx' j u)
  subst X'
  have ey : Y = Y' := by
    funext j
    obtain ⟨_,hy⟩ := hr j
    obtain ⟨_,hy'⟩ := hr' j
    exact hy.symm.trans hy'
  subst Y'
  exact LinearMap.ext fun u => Subtype.ext (tendsto_nhds_unique (hs u) (hs' u))

theorem Lift.add (h : Lift C A D) (k : Lift C A' D') : Lift C (A + A') (D + D') := by
  obtain ⟨X,Y,hx,hr,hs⟩ := h
  obtain ⟨X',Y',hx',hr',hs'⟩ := k
  refine ⟨fun j => X j + X' j,fun j => Y j + Y' j,?_,
    fun j => originalRNReadEq_add851 B C.R C.addClosed C.addLaw (hr j) (hr' j),?_⟩
  · intro j u
    simp only [LinearMap.add_apply,Submodule.coe_add,ContinuousLinearMap.add_apply,hx,hx']
  · intro u
    simpa only [ContinuousLinearMap.add_apply,Finset.sum_add_distrib,LinearMap.add_apply,
      Submodule.coe_add] using (hs u).add (hs' u)

theorem Lift.smul (h : Lift C A D) (z : ℂ) : Lift C (z • A) (z • D) := by
  obtain ⟨X,Y,hx,hr,hs⟩ := h
  refine ⟨fun j => z • X j,fun j => z • Y j,?_,
    fun j => originalRNReadEq_smul851 B C.R C.smulClosed C.smulLaw (hr j) z,?_⟩
  · intro j u
    simp only [LinearMap.smul_apply,Submodule.coe_smul,ContinuousLinearMap.smul_apply,hx]
  · intro u
    simpa only [ContinuousLinearMap.smul_apply,← Finset.smul_sum,LinearMap.smul_apply,
      Submodule.coe_smul] using (hs u).const_smul z

variable (h : Links C U M hGen)
include h in
theorem Links.unit : Lift C 1 1 :=
  ⟨S.resolution.band,C.spectrum.resolution.band,fun _ _ => rfl,h.band,
    fun u => C.spectrum.resolution.exhaustive u⟩

include h in
theorem Links.zero : Lift C 0 0 := by
  simpa only [zero_smul] using h.unit.smul 0

include h in
theorem Links.smear (i : Bool × W) (f : SpaceTest) :
    Lift C (F.smear i f).act (U.fields.smear i f).act := by
  let X := originalU06RNFullRegister851 (M i) f
  let Y := U.F.forward i f
  refine ⟨fun j => X.cols j * S.resolution.band j,
    fun j => Y.cols j * C.spectrum.resolution.band j,?_,
    fun j => originalRNReadEq_mul851 B C.R C.mulClosed C.mulLaw (h.read i f j) (h.band j),?_⟩
  · intro j u
    rw [h.original,← originalU06RNFullRegister_act851]
    exact X.onBand j u
  · intro u
    exact (actualRNFieldColumn_summable _ Y.cols Y.m Y.K Y.Knonneg Y.Kbound u).hasSum.tendsto_sum_nat

#print axioms XuGap.SelectedSector.Lift
#print axioms XuGap.SelectedSector.Lift.eq
#print axioms XuGap.SelectedSector.Lift.add
#print axioms XuGap.SelectedSector.Lift.smul
#print axioms XuGap.SelectedSector.Links.unit
#print axioms XuGap.SelectedSector.Links.zero
#print axioms XuGap.SelectedSector.Links.smear
end XuGap.SelectedSector
