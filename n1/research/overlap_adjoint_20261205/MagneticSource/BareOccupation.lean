import BareWilson

/-!
# Occupied subspaces of the microscopic periodic and antiperiodic Wilson kernels
-/
noncomputable section
namespace XuGap.MagneticGrid
open scoped InnerProductSpace BigOperators
set_option maxHeartbeats 1350000
set_option maxRecDepth 4000

open Finset Submodule Module
open XuGap.MagneticFock947
open XuGap.ActualFiniteSU2OverlapU01 (Site Slot Op Config)
variable {n : ℕ}
open XuGap.ActualFiniteSU2OverlapU01 (spinJ liftSpin gammaSpin gradingSpin chir adjColor
  advance polarity slack signCoeff wilsonX wilsonH wilsonLap wilsonDiff shift spinSeam)
open XuGap.ActualNativeQuaternionicMatrix
open Matrix
open scoped ComplexConjugate
variable {I : Type} [Fintype I] [DecidableEq I]
variable {J A B : Matrix I I ℂ}

theorem spin_action (u : Fields n) :
    flatten n (gridJ physicalJ u) = -(spinAct n *ᵥ star (flatten n u)) := by
  funext i
  change gridJ physicalJ u i.1 i.2.2 i.2.1 = _
  rw [gridJ_apply,PiLp.neg_apply,PiLp.neg_apply]
  simp [spinAct,mulVec,dotProduct,Slot,Fintype.sum_prod_type,liftSpin,ite_and]
  rfl

theorem commutes_on_fields {M : Op n} (e : jReal (spinAct n) M) (u : Fields n) :
    onFields M (gridJ physicalJ u) = gridJ physicalJ (onFields M u) := by
  have a : star (M *ᵥ flatten n u) = M.map star *ᵥ star (flatten n u) :=
    funext (RingHom.map_mulVec (starRingEnd ℂ) M (flatten n u))
  apply (flatten n).injective
  unfold jReal at e
  rw [flatten_onFields,spin_action,spin_action,flatten_onFields,a,mulVec_neg,
    mulVec_mulVec,mulVec_mulVec,e]

theorem invariant_range {M : Op n} (e : jReal (spinAct n) M) :
    ∀ u ∈ occupied M, gridJ physicalJ u ∈ occupied M := by
  rintro _ ⟨u,rfl⟩
  exact ⟨_,commutes_on_fields e u⟩

variable [NeZero n]

def fineOccupied (U : Config n) (w : Site n → Fin 4 → ℝ) : Op n :=
  (1/2:ℂ) • (1 + polarity (fineKernel U w))

theorem fine_invariant (U : Config n) (w : Site n → Fin 4 → ℝ) :
    ∀ u ∈ occupied (fineOccupied U w), gridJ physicalJ u ∈ occupied (fineOccupied U w) :=
  invariant_range (real_scaled (jReal_add _ _ _ (jReal_one _) (real_polar (kernel_real U w)))
    _ (by norm_num))

def periodicSpace (U : Config n) := occupied (fineOccupied (seam U) 1)

theorem periodic_order (U : Config n) : ∃ k, Nonempty (Roster (periodicSpace U) k) :=
  roster_exists _ (fine_invariant _ _)

theorem physical_order (U : Config n) :
    ∃ k, Nonempty (Roster (occupied ((1/2:ℂ) • (1 + polarity (wilsonH U)))) k) := by
  rw [←anti_kernel]
  exact roster_exists _ (fine_invariant U antiphase)

end XuGap.MagneticGrid
end

#print axioms XuGap.MagneticGrid.spin_action
#print axioms XuGap.MagneticGrid.commutes_on_fields
#print axioms XuGap.MagneticGrid.invariant_range
#print axioms XuGap.MagneticGrid.fine_invariant
#print axioms XuGap.MagneticGrid.periodic_order
#print axioms XuGap.MagneticGrid.physical_order
