import YM.Massive.Target.Statement
import QcdFit

/-! # The six-flavor fit in the original QCD statement

This file imports the public target and the two arithmetic modules.
No proof of the continuum theorem is imported. -/
set_option autoImplicit false
noncomputable section
namespace QcdTarget
open YM.Massive YM.MassiveCompletion.SixFit YM.MassiveCompletion.SixFit.Squares
open YM.Massive.PCAC.Readout Filter
open scoped Topology

variable {C : Sequence} {s : Signals} {F : Fields} {A : MassFields}

theorem same_loss (b : PairMass) (u : Mass) :
    Signals.loss b u = objective b u := QcdFit.loss b u

/-- The fitted masses appearing inside the field identities are fixed by
the numerical readings. All the other inequalities in Masses follow. -/
theorem numerical (r : s.Read C) (h : ∀ i j, s.axial i j = s.axial j i) :
    s.Masses ↔ s.bMass = average s.axial := by
  constructor
  · intro a
    apply unique s.axial s.bMass (fun i j _ => h i j)
    intro x
    rw [← same_loss,← same_loss]
    exact a.fitted x
  intro e
  obtain ⟨p,u,b,d,x,y⟩ := QcdFit.calibration r.room r.signalPos r.separated h r.axialPaid r.polarPaid
  constructor
  · intro v
    rw [e,same_loss,same_loss]
    exact p v
  · intro v n
    rw [e] at n
    rw [e,same_loss,same_loss]
    exact u v n
  · intro i
    rw [e]
    linarith only [b i,r.room]
  · rw [e]
    exact d
  · exact x
  · intro i j n
    rw [e]
    exact y i j n

theorem estimates (r : s.Read C) (h : ∀ i j, s.axial i j = s.axial j i) (a : s.Masses) :
    (∀ i, |s.bMass i - s.rg i| ≤ 3*s.margin/200) ∧
    ∀ i j, i ≠ j →
      |(s.bMass i - s.bMass j) - (s.rg i - s.rg j)| ≤ s.margin/50 ∧
      297*s.margin/100 ≤ s.bMass i + s.bMass j ∧
      98*s.margin/100 ≤ |s.bMass i - s.bMass j| ∧
      |s.axial i j / (s.bMass i + s.bMass j) - 1| ≤ 4/297 ∧
      |s.polar i j / (s.bMass i - s.bMass j) - 1| ≤ 3/98 := by
  let Z : ComplexPairs := fun i j => (s.axial i j : ℂ)
  have e : pairRead Z = s.axial := by
    ext i j
    simp only [pairRead,Z,Complex.ofReal_re,h j i]
    ring
  have b : s.bMass = estimate Z := by rw [estimate,e,(numerical r h).mp a]
  have g : ∀ i j, i ≠ j → ‖Z i j - ((s.rg i + s.rg j : ℝ) : ℂ)‖ ≤ s.margin/100 := by
    intro i j n
    unfold Z
    rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
    exact r.axialPaid i j n
  rw [b]
  obtain ⟨x,y⟩ := QcdFit.stability g
  constructor
  · intro i
    linarith only [x i]
  intro i j n
  exact ⟨by linarith only [y i j n],
    QcdFit.ratios r.room g r.signalPos n (r.separated i j n) (r.axialPaid i j n) (r.polarPaid i j n)⟩

/-- Once both denominators have been checked, the two rescaled
identities require no new field estimate. -/
theorem identities (a : s.Masses) (F : Fields) (A : MassFields)
    {i j : Copies} (n : i ≠ j) :
    (Signals.divergence F (A.axial F i j) = (s.axial i j : ℂ) • A.pseudo F i j ↔
     Signals.divergence F (A.axial F i j) =
       ((s.bMass i+s.bMass j : ℝ) : ℂ) • s.renP F A i j) ∧
    (Signals.divergence F (A.polar F i j) = (s.polar i j : ℂ) • A.scalar F i j ↔
     Signals.divergence F (A.polar F i j) =
       ((s.bMass i-s.bMass j : ℝ) : ℂ) • s.renS F A i j) := by
  have p : s.bMass i + s.bMass j ≠ 0 := (add_pos (a.positive i) (a.positive j)).ne'
  have v : s.bMass i - s.bMass j ≠ 0 := sub_ne_zero.mpr (a.distinct.ne n)
  rw [Signals.renP,Signals.renS,smul_smul,smul_smul,← Complex.ofReal_mul,← Complex.ofReal_mul,
    mul_div_cancel₀ _ p,mul_div_cancel₀ _ v]
  exact ⟨Iff.rfl,Iff.rfl⟩

/-- Read the quantifiers of the actual target. The selected sequence
is allowed to depend on both the tolerance and reference coupling. -/
theorem consequences (g : Goal) (ε : ℝ) (p : 0 < ε) :
    ∀ᶠ β in atTop, ∃ (C : Sequence) (s : Signals),
      C.Path β ε ∧ s.Read C ∧ s.Masses ∧ s.bMass = average s.axial ∧
      (∀ i, |s.bMass i - s.rg i| ≤ 3*s.margin/200) ∧
      ∀ i j, i ≠ j → |(s.bMass i - s.bMass j) - (s.rg i - s.rg j)| ≤ s.margin/50 := by
  filter_upwards [g ε p] with β t
  obtain ⟨C,_,_,_,s,_,_,_,_,_,_,path,_,r,_,_,_,pcac,a,_⟩ := t
  obtain ⟨f,d⟩ := estimates r pcac.axialCross a
  exact ⟨C,s,path,r,a,(numerical r pcac.axialCross).mp a,f,fun i j n => (d i j n).1⟩

end QcdTarget
end
