import TwistedVacuum.LowHalf

/-! Both endpoints of a supported link must belong to the open half. -/
noncomputable section
namespace PairedWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology MeasureTheory TwistedVacuum
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeContinuityU01
open scoped ComplexConjugate
open XuGap.ActualU1GaugeAdmissionU01 XuGap.ActualMicroscopicRowsU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap LatticeDag.Periodic
open XuGap.ActualU1AdjointAlgebraU01
open scoped Matrix Matrix.L2OpNorm
open XuGap.ActualU1BlockShiftU01
variable {n : ℕ} {a : Fin 4}
variable [NeZero n]

def Interior (a : Fin 4) (f : Config n → ℂ) : Prop :=
  ∀ U V, (∀ x μ, low a x → low a (advance x μ) → U (x,μ) = V (x,μ)) → f U = f V

theorem Interior.left {f : Config n → ℂ} (h : Interior a f)
    (hn : EvenBox n) (U V : Config n) : f (paste a U V) = f U := by
  apply h
  intro x μ hx hy
  apply paste_pos _ _ hx
  rintro ⟨rfl,hb⟩
  exact internal hn hx hy hb

theorem Interior.right {f : Config n → ℂ} (h : Interior a f)
    (hn : EvenBox n) (U V : Config n) : f (mirror a (paste a U V)) = f V := by
  apply h
  intro x μ hx hy
  by_cases e : μ = a
  · subst μ
    have hb := back_inside hn (internal hn hx hy)
    have hs : ¬ low a (back a x) := reflected_high hn hy
    rw [mirror_normal,paste_neg _ _ hs (fun he => hb.1 he.2),mirror_normal,back_twice,inv_inv]
  · rw [mirror_tangent _ _ _ e,
      paste_neg _ _ (reflected_high hn hx) (fun he => e he.1),
      mirror_tangent _ _ _ e,reflect_twice]

#print axioms PairedWords.Interior
#print axioms PairedWords.Interior.left
#print axioms PairedWords.Interior.right

end PairedWords
end
