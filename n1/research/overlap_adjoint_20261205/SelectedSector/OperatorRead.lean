import SelectedSector.Links
import XuGap.OriginalRNReadMultiplierNorm851
import XuGap.OriginalRNClosureReadNorm851

/-! All bounded comparisons use the one original norm closure.
The contractive map acts on an ordered expression before taking
its norm. No change of central sample occurs in any limit. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open scoped CompactlySupported
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {S : JointSpectrum H} {B : ℕ → H →L[ℂ] H} {v : ℕ → K} {r : ℕ → ℕ → ℕ}
    {hMem : ∀ f : C_c(FourMomentum,ℝ), S.read (actualCompactRealSymbol f) ∈ closure (range B)}
    {C : ActualRNClosureSpectrum S B v r hMem}

abbrev OperatorRead (C : ActualRNClosureSpectrum S B v r hMem) :=
  OriginalRNReadEq851 B C.R

variable {a a' : H →L[ℂ] H} {b b' : K →L[ℂ] K}

theorem OperatorRead.mul (h : OperatorRead C a b) (g : OperatorRead C a' b') :
    OperatorRead C (a*a') (b*b') :=
  originalRNReadEq_mul851 B C.R C.mulClosed C.mulLaw h g

theorem OperatorRead.add (h : OperatorRead C a b) (g : OperatorRead C a' b') :
    OperatorRead C (a+a') (b+b') :=
  originalRNReadEq_add851 B C.R C.addClosed C.addLaw h g

theorem OperatorRead.sub (h : OperatorRead C a b) (g : OperatorRead C a' b') :
    OperatorRead C (a-a') (b-b') :=
  originalRNReadEq_sub851 B C.R C.addClosed C.smulClosed C.addLaw C.smulLaw h g

theorem OperatorRead.smul (h : OperatorRead C a b) (z : ℂ) :
    OperatorRead C (z • a) (z • b) :=
  originalRNReadEq_smul851 B C.R C.smulClosed C.smulLaw h z

theorem OperatorRead.adjoint (h : OperatorRead C a b) :
    OperatorRead C (ContinuousLinearMap.adjoint a) (ContinuousLinearMap.adjoint b) :=
  originalRNReadEq_star851 B C.R C.starClosed C.starLaw h

theorem OperatorRead.bound (h : OperatorRead C a b) : ‖b‖ ≤ ‖a‖ :=
  originalRNReadEq_norm851 B C.R C.smulClosed C.smulLaw C.cost h

theorem OperatorRead.limit {ι : Type} {l : Filter ι} [l.NeBot]
    {f : ι → H →L[ℂ] H} {g : ι → K →L[ℂ] K}
    (h : ∀ i, OperatorRead C (f i) (g i)) (hf : Tendsto f l (𝓝 a))
    (hg : Tendsto g l (𝓝 b)) : OperatorRead C a b := by
  choose hm he using h
  have ha := isClosed_closure.mem_of_tendsto hf (Eventually.of_forall hm)
  have hb : Tendsto (fun i => (⟨f i,hm i⟩ : closure (range B))) l (𝓝 ⟨a,ha⟩) :=
    tendsto_subtype_rng.mpr hf
  have ht := (C.cont.continuous.continuousAt.tendsto.comp hb)
  exact ⟨ha,tendsto_nhds_unique ht (by simpa only [Function.comp_def,he] using hg)⟩

theorem OperatorRead.compact (C : ActualRNClosureSpectrum S B v r hMem)
    (f : C_c(FourMomentum,ℂ)) : OperatorRead C (S.read f) (C.spectrum.read f) :=
  ⟨_,(C.compact f).symm⟩

#print axioms XuGap.SelectedSector.OperatorRead
#print axioms XuGap.SelectedSector.OperatorRead.mul
#print axioms XuGap.SelectedSector.OperatorRead.add
#print axioms XuGap.SelectedSector.OperatorRead.sub
#print axioms XuGap.SelectedSector.OperatorRead.smul
#print axioms XuGap.SelectedSector.OperatorRead.adjoint
#print axioms XuGap.SelectedSector.OperatorRead.bound
#print axioms XuGap.SelectedSector.OperatorRead.limit
#print axioms XuGap.SelectedSector.OperatorRead.compact
end XuGap.SelectedSector
