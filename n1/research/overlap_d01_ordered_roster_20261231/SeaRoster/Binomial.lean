import SeaRoster.SumEdge
import SeaRoster.Children

/-! An exact choice of high positions, with no ordering or independence hypothesis on the physical coefficients. -/
noncomputable section
open MeasureTheory Filter Topology
open scoped Matrix Matrix.L2OpNorm InnerProductSpace ComplexConjugate BigOperators Classical
namespace XuGap.SeaRoster

set_option maxHeartbeats 1400000
set_option maxRecDepth 4300

open ActualFiniteSU2OverlapU01 ActualU1AdjointAlgebraU01 ActualU1WilsonFrameU01
  ActualU1BlockShiftU01 SeaRows SeaRoots
  ActualD01NativeInverse ActualD01SpectralProjection ActualU1PolaritySpectralU01 ActualU2GWAlgebra
open SeaSpectator SeaRecords SeaFrames SeaFloor
open ActualU2GaugeMass ActualD01SpectralCharge ActualU2SpinReality ActualU2AdmittedSkew
open SeaHopping
open SeaTranslations
open SeaFilter
open SeaWidths SeaGeometry
open SeaZero
open SeaRatio
open SeaMoment
open SeaLocal
open SeaIsotropy
open SeaChiral
open SeaMeasured
open SeaFour
open OriginalMeasure.Occupied (fieldKet field_read blade)
variable {α γ : Type*} {k d : ℕ}
variable (flag : γ → Bool)
variable [Fintype γ] {T H : ℝ}
variable (Q : α → α → γ → γ → ℝ) (P : α → Prop)
variable (qt : 0 ≤ T) (qh : 0 ≤ H) (nn : ∀ a b c e, 0 ≤ Q a b c e)
variable (plainBound : ∀ a b, P a → P b → ∑ u, ∑ v, Q a b u v ≤ T)
variable (hotBound : ∀ a b, P a → P b → ∑ u, ∑ v, marked flag u v (Q a b u v) ≤ H)

include qt qh nn plainBound hotBound in
theorem binomial (j : ℕ) (f : Fin (2*j) → α) (h : ∀ i, P (f i)) (s : ℕ) :
    part flag Q j s f ≤ allowance T H j s := by
  induction j generalizing s with
  | zero =>
    cases s with
    | zero => simp [part,gate_zero,majorant,allowance,matchCount]
    | succ s =>
      apply le_trans _ (allowance_nn qt qh _ _)
      have h0 : ¬ 2*(s+1) ≤ 0+1 := by omega
      simp [part,gate,passes,count,h0]
  | succ j ih =>
    have edge (a b : α) (u : P a) (v : P b) (g : Fin (2*j) → α) (w : ∀ i, P (g i)) :
        subtotal flag Q s a b g ≤ portion T H j s :=
      edge_bound flag (Q a b) (majorant Q j g) qt qh (nn a b) (majorant_nn nn j g)
        (plainBound a b u v) (hotBound a b u v) (ih g w) s
    rw [split_bound,← portions]
    have v : ∀ i, P (take f i) := fun i => h (Fin.castAdd 2 i)
    have z : P (tip f) := h _
    have y : P (nextToLast f) := h _
    have q (i : Fin (2*j)) : ∀ l, P (bump f i l) := by
      intro l
      by_cases e : l = i
      · subst l
        simpa only [bump,Function.update_self] using y
      simpa only [bump,Function.update_of_ne e] using v l
    apply le_trans (add_le_add (edge _ _ z y _ v) (Finset.sum_le_sum
      (s:=Finset.univ) (fun i _ => edge _ _ z (v i) _ (q i))))
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    change portion T H j s + ((2*j:ℕ):ℝ) * portion T H j s ≤ _
    push_cast
    exact le_of_eq (by ring)

#print axioms XuGap.SeaRoster.binomial

end XuGap.SeaRoster
