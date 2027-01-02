import SelectedSector.FiniteMatch
import SelectedSector.EmptyEntry

/-! Calibrate the time-axis site with one normalized AP pair at
cofinal cutoff and volume. The unknown expectation is absent from
the comparison, and the implication is reversible. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open NativeOriginalFreeSpectator947
variable {W I : Type} [AddCommGroup W] [Module ℂ W]
    {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {P : Module.End ℂ W} {T : SiteData I W}
variable {D K : Type*} {p : Filter D} {c : D → Filter K}
    {f g : D → K → ℂ} {z w : ℂ}

def CommonSite.calibration (u : CommonSite J P T)
    (p : Filter D) (c : D → Filter K) (f : D → K → ℂ) : Prop :=
  ∃ i, (∀ j, u.move true j i = 0) ∧
    atUnit T (J.π false J.one) i (J.π false J.one) = 1 ∧
    FiniteMatch p c f (T.obs i (diagonal (side ((family T).radius (generator i)))) s s)

theorem CommonSite.calibration_iff (u : CommonSite J P T) [p.NeBot] [∀ d, (c d).NeBot]
    (h : OrderedLimit p c f z) : u.calibration p c f ↔ u.empty z := by
  constructor
  · rintro ⟨i,h₁,h₂,h₃⟩
    exact ⟨i,h₁,h₂,h.identify h₃⟩
  · rintro ⟨i,h₁,h₂,h₃⟩
    exact ⟨i,h₁,h₂,h₃.symm ▸ h.matches⟩

#print axioms XuGap.SelectedSector.CommonSite.calibration
#print axioms XuGap.SelectedSector.CommonSite.calibration_iff
end XuGap.SelectedSector
