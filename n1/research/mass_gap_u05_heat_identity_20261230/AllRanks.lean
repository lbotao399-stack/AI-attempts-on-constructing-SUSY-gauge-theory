import ThermalWords.Equation

/-! Every degree of a Gaussian state, in the regulator's site, spin and color order. -/
noncomputable section
namespace ThermalWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function
open XuGap.ActualFiniteSU2OverlapU01
open TwistedVacuum PairedWords
open scoped Matrix Matrix.L2OpNorm ComplexConjugate
variable {n : ℕ} {A : Type} [NormedRing A] [NormedAlgebra ℂ A]
variable (F : Fermions (Slot n) A)
open XuGap.ActualU2SpinReality XuGap.ActualU2GWAlgebra
variable [NeZero n] {r : ℂ}
open XuGap.OriginalMeasure
variable {S : Op n} {K : A} {k : ℕ}

def productRows (x : Slot n → A) (w : Fin k → Slot n) : A :=
  (List.ofFn fun i => x (w i)).prod

def top (x : Slot n → A) := productRows x (slotOrder n).symm

def source (S : Op n) (w : Fin k → Slot n) :=
  orderedWord (slotCount n) k (orderedMatrix (charge * S))
    (fun j i => if (slotOrder n).symm i = w j then 1 else 0)

omit [NeZero n] in
theorem source_value (M : Op n) (w : Fin k → Slot n) :
    source M w = value (orderedMatrix (charge * M)) (slotOrder n ∘ w) := by
  unfold source value
  congr 1
  funext j i
  change (if (slotOrder n).symm i = w j then (1:ℂ) else 0) = (if (slotOrder n) (w j) = i then 1 else 0)
  exact if_congr ((slotOrder n).symm_apply_eq.trans eq_comm) rfl rfl

theorem all_ranks (h : Filled F occupation) (hr : r ≠ 0) (e : Equation F S r K)
    (s : Skew (orderedMatrix (charge * S))) (w : Fin k → Slot n) :
    F.vacuum (productRows (mixed F r) w * K) =
      source S w * F.vacuum (top (mixed F r) * K) := by
  haveI : NeZero (slotCount n) := ⟨by rw [slotCount_eq]; exact Nat.mul_ne_zero (by decide) (pow_ne_zero _ (NeZero.ne n))⟩
  rw [source_value]
  have c := columns F h hr e
  simpa only [chain,productRows,top,enumerate,evaluate,LinearMap.coe_mk,AddHom.coe_mk,
    Function.comp_apply,id_eq,Equiv.symm_apply_apply] using
    identify _ (evaluate F K) c.anti s c.rule (slotOrder n ∘ w)

#print axioms ThermalWords.productRows
#print axioms ThermalWords.top
#print axioms ThermalWords.source
#print axioms ThermalWords.source_value
#print axioms ThermalWords.all_ranks

end ThermalWords
end
