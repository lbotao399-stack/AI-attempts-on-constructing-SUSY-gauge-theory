import IndexFour.Statements
import AffineLinks.Budget

/-! Plaquette error as a distance between ordered products on the original site type. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm ComplexConjugate BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open WilsonCompare IndexTransport
open AffineLinks IndexFour
namespace LatticeLinks

variable {X : Type} (S : Sites X) (μ : Fin 4) (U : Links X)

def flat (x : X) (i j : Fin 4) := gap
  (U (x,i)*U (S.step i x,j)) (U (x,j)*U (S.step j x,i))

theorem flat_nonneg (x : X) (i j : Fin 4) : 0 ≤ flat S U x i j :=
  gap_nonneg _ _

theorem flat_diag (x : X) (i : Fin 4) : flat S U x i i = 0 :=
  gap_zero _

theorem flat_swap (x : X) (i j : Fin 4) : flat S U x i j = flat S U x j i :=
  gap_symm _ _

theorem defect_iff {e : ℝ} :
    Defect S U e ↔ ∀ x i j, flat S U x i j ≤ e := by
  simp only [Defect,flat,AffineLinks.gap,fund_mul,fund]

def upper (x : X) (ν : Fin 4) :=
  carry (U (x,μ)) (U (S.step μ x,ν)) (U (S.step ν x,μ))

theorem upper_gap (x : X) (ν : Fin 4) :
    gap (U (x,ν)) (upper S μ U x ν) = flat S U x μ ν :=
  AffineLinks.cross _ _ _ _

theorem upper_flat (x : X) (i j : Fin 4) :
    gap (upper S μ U x i * upper S μ U (S.step i x) j)
        (upper S μ U x j * upper S μ U (S.step j x) i) = flat S U (S.step μ x) i j := by
  unfold upper flat
  rw [S.comm j i x, S.comm μ i x, S.comm μ j x]
  exact boundary _ _ _ _ _ _ _ _

end LatticeLinks

#print axioms LatticeLinks.flat_nonneg
#print axioms LatticeLinks.flat_diag
#print axioms LatticeLinks.flat_swap
#print axioms LatticeLinks.defect_iff
#print axioms LatticeLinks.upper_gap
#print axioms LatticeLinks.upper_flat
