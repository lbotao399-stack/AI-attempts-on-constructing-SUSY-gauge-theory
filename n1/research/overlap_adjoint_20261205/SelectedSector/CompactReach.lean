import SelectedSector.HeatChain
import XuGap.ActualContinuumSmearShift
import XuGap.ActualSectorsSameRead
import XuGap.ActualJointMeasureCharacters
import XuGap.CyclicMultiplier

/-! Compact words span a translation-invariant space even prior to
cyclicity or construction of the superalgebra. Its orthogonal complement
is invariant under every bounded spectral multiplier. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}
variable [CompleteSpace H]
variable {ι : Type} (M : ι → OriginalU06HeatFamily851 S) (Ω : S.resolution.smooth)

def Insert.shift (x : Momentum) (a : Insert ι) : Insert ι :=
  ⟨a.i,actualTestShift x a.f,actualTestShift_compact a.f a.compact x⟩

theorem shift_chain (hΩ : S.cut 0 Ω = Ω) (x : Momentum) (l : List (Insert ι)) :
    S.translate x (chain (Insert.act M) Ω l) =
      chain (Insert.act M) Ω (l.map (Insert.shift x)) := by
  induction l with
  | nil => exact Subtype.ext (S.fixed_of_ground hΩ _)
  | cons a l ih =>
    change S.translate x (originalU06ActualSmear851 (M a.i) a.f (chain (Insert.act M) Ω l)) =
      originalU06ActualSmear851 (M a.i) (actualTestShift x a.f)
        (chain (Insert.act M) Ω (l.map (Insert.shift x)))
    rw [←ih,originalU06ActualSmear_shift851 (M a.i) x a.f _ (by
      intro y; rw [actualTestShift_apply,add_sub_cancel_right])]

def compactSpan : Submodule ℂ H :=
  Submodule.span ℂ (range (fun l => (chain (Insert.act M) Ω l:H)))

theorem compact_orthogonal (v : H) :
    v ∈ (compactSpan M Ω)ᗮ ↔ ∀ l, ⟪v,(chain (Insert.act M) Ω l:H)⟫_ℂ = 0 := by
  rw [Submodule.mem_orthogonal']
  refine ⟨fun h l => h _ (Submodule.subset_span ⟨l,rfl⟩),?_⟩
  intro h u hu
  unfold compactSpan at hu
  induction hu using Submodule.span_induction with
  | mem x hx => obtain ⟨l,rfl⟩ := hx; exact h l
  | zero => simp
  | add x y _ _ hx hy => rw [inner_add_right,hx,hy,zero_add]
  | smul z x _ hx => rw [inner_smul_right,hx,mul_zero]

variable (hΩ : S.cut 0 Ω = Ω)
include hΩ

theorem compact_spectral {u : H} (hu : u ∈ (compactSpan M Ω)ᗮ)
    {f : FourMomentum → ℂ} (hf : BoundedSymbol f) :
    S.read f u ∈ (compactSpan M Ω)ᗮ := by
  rw [compact_orthogonal] at hu ⊢
  intro l
  rw [S.starLaw hf]
  have h : ∀ x, ⟪u,S.U x (chain (Insert.act M) Ω l)⟫_ℂ = ⟪(0:H),S.U x (0:H)⟫_ℂ := by
    intro x
    rw [inner_zero_left,←actualJointMeasure_splitVector x]
    change ⟪u,(S.translate (jointVector x) (chain (Insert.act M) Ω l):H)⟫_ℂ = 0
    rw [shift_chain M Ω hΩ]
    exact hu _
  exact (actualSectorsSameRead S _ _ _ _ h hf.conjugate).trans (inner_zero_left _)

theorem compact_read {u : H} (hu : u ∈ (compactSpan M Ω).topologicalClosure)
    {f : FourMomentum → ℂ} (hf : BoundedSymbol f) :
    S.read f u ∈ (compactSpan M Ω).topologicalClosure := by
  rw [←Submodule.orthogonal_orthogonal_eq_closure] at hu ⊢
  intro v hv
  rw [←inner_conj_symm,S.starLaw hf]
  exact (congrArg (starRingEnd ℂ) (Submodule.inner_left_of_mem_orthogonal
    (compact_spectral M Ω hΩ hv hf.conjugate) hu)).trans (map_zero _)

#print axioms XuGap.SelectedSector.Insert.shift
#print axioms XuGap.SelectedSector.shift_chain
#print axioms XuGap.SelectedSector.compactSpan
#print axioms XuGap.SelectedSector.compact_orthogonal
#print axioms XuGap.SelectedSector.compact_spectral
#print axioms XuGap.SelectedSector.compact_read
end XuGap.SelectedSector
