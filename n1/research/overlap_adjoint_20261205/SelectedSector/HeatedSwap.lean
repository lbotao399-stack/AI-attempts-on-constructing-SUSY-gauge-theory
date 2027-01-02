import SelectedSector.HeatChain
import SelectedSector.MatrixLift

/-! Spacelike interchange can be tested by a scalar at arbitrary
independent positive regulator heights tending to zero. Ordered
operator products enter only after taking the original limit. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}
variable {ι : Type} (M : ι → OriginalU06HeatFamily851 S)
variable {V : Type} [AddCommGroup V] [Module ℂ V] (D : Variations S V)

def HeatedSwap (D : Variations S V) (M : ι → OriginalU06HeatFamily851 S)
    (a b : Insert ι) (p q : Bool) : Prop :=
  ∀ w, ∃ k r : ℕ → ℕ → ℕ, (∀ j, Tendsto (fun n => k n j) atTop atTop) ∧
    (∀ j, Tendsto (fun n => r n j) atTop atTop) ∧ Tendsto (fun n =>
      ⟪heatChain M (k n) (D.read w) [a,b],(D.read w:H)⟫_ℂ -
      (if p && q then (-1:ℂ) else 1) * ⟪heatChain M (r n) (D.read w) [b,a],(D.read w:H)⟫_ℂ)
        atTop (𝓝 0)

variable [CompleteSpace H] {D M} {a b : Insert ι} {p q : Bool}

theorem HeatedSwap.diagonal (h : HeatedSwap D M a b p q) (w : V) :
    ⟪a.act M (b.act M (D.read w)),D.read w⟫_ℂ =
      ⟪(if p && q then -(b.act M * a.act M) else b.act M * a.act M) (D.read w),D.read w⟫_ℂ := by
  obtain ⟨k,r,hk,hr,ht⟩ := h w
  have he := (heatChain_limit M [a,b] hk (D.read w)).inner (𝕜:=ℂ)
    (tendsto_const_nhds (x:=(D.read w:H)))
  have hf := (heatChain_limit M [b,a] hr (D.read w)).inner (𝕜:=ℂ)
    (tendsto_const_nhds (x:=(D.read w:H)))
  have hw := sub_eq_zero.mp (tendsto_nhds_unique
    (he.sub (hf.const_mul (if p && q then (-1:ℂ) else 1))) ht)
  split_ifs at hw ⊢
  · rw [LinearMap.neg_apply,inner_neg_left]
    rw [neg_one_mul] at hw
    exact hw
  · rw [one_mul] at hw
    exact hw

theorem HeatedSwap.locality (h : HeatedSwap D M a b p q) :
    a.act M * b.act M = if p && q then -(b.act M * a.act M) else b.act M * a.act M := by
  let X := a.act M * b.act M
  let Y := if p && q then -(b.act M * a.act M) else b.act M * a.act M
  have he := polar_diagonal (X.comp D.read) D.read (Y.comp D.read) D.read h.diagonal
  apply originalU06ActualLocality851 D.read D.graph (M a.i) (M b.i) a.f b.f p q
  intro u v
  have hx : ⟪(a.act M (b.act M (D.read u)):H),(D.read v:H)⟫_ℂ =
      ⟪(Y (D.read u):H),(D.read v:H)⟫_ℂ := he u v
  refine hx.trans ?_
  unfold Y
  split
  · rw [LinearMap.neg_apply,Submodule.coe_neg,inner_neg_left]
    rfl
  · rfl

#print axioms XuGap.SelectedSector.HeatedSwap
#print axioms XuGap.SelectedSector.HeatedSwap.diagonal
#print axioms XuGap.SelectedSector.HeatedSwap.locality
end XuGap.SelectedSector
