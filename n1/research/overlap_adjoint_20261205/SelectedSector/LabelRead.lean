import SelectedSector.LinearRead
import SelectedSector.Current

/-! The two physical charge variations, linear field labels, projections,
adjoints and the identity field use the original coefficients. Detecting
nonzero labels on the chosen sector is a separate condition. -/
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

variable (h : Links C U M hGen) {Q bar : Fin 2 → Module.End ℂ W} {s : W}
    {J : Current Q bar s} (T : Tags F Q bar)

def Links.linear (f : OriginalRealCompactTest) (p : Bool) :
    W →ₗ[ℂ] Module.End ℂ C.spectrum.resolution.smooth where
  toFun w := (U.fields.smear (p,w) f.val).act
  map_add' w z := by
    apply (h.smear (p,w+z) f.val).eq ((h.smear (p,w) f.val).add (h.smear (p,z) f.val))
    rw [← T.read,← T.read,← T.read,map_add]
  map_smul' c w := by
    change (U.fields.smear (p,c • w) f.val).act = c • (U.fields.smear (p,w) f.val).act
    apply (h.smear (p,c • w) f.val).eq ((h.smear (p,w) f.val).smul c)
    rw [← T.read,← T.read,map_smul]

def Links.tags : Tags U.fields Q bar where
  K := h.operators T.K
  R := h.linear T
  read _ _ _ := rfl
  parity i := by rw [h.parity]; exact T.parity i
  hq j p w := T.hq j p w
  hb j p w := T.hb j p w

variable (N : Laws J F)

theorem Links.project (f : OriginalRealCompactTest) (p t : Bool) (w : W) :
    (h.tags N.tags).R f t (J.π p w) =
      if p = t then (h.tags N.tags).R f t w else 0 := by
  have hp := N.faithful.proj f p t w
  split <;> rename_i he
  · rw [if_pos he,N.tags.read,N.tags.read] at hp
    exact (h.smear _ _).eq (h.smear _ _) hp
  · rw [if_neg he,N.tags.read] at hp
    exact (h.smear _ _).eq h.zero hp

theorem Links.one (f : OriginalRealCompactTest) :
    (h.tags N.tags).R f false J.one = (∫ x, f.val x) • 1 := by
  have he := N.one f
  rw [N.tags.read] at he
  exact (h.smear _ _).eq (h.unit.smul _) he

def Separated (G : ContinuumFields S.resolution (Bool × W)) : Prop :=
  ∀ w : W, (∀ (f : OriginalRealCompactTest) p, (G.smear (p,w) f.val).act = 0) → w = 0

def Links.laws (hd : Separated U.fields) : Laws J U.fields where
  tags := h.tags N.tags
  faithful := ⟨N.faithful.total,h.project N,hd⟩
  star p w := by rw [h.star]; exact N.star p w
  one := h.one N

#print axioms XuGap.SelectedSector.Links.linear
#print axioms XuGap.SelectedSector.Links.tags
#print axioms XuGap.SelectedSector.Links.project
#print axioms XuGap.SelectedSector.Links.one
#print axioms XuGap.SelectedSector.Separated
#print axioms XuGap.SelectedSector.Links.laws
end XuGap.SelectedSector
