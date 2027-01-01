import LatticeLinks.Links

/-! The original split record with both endpoint estimates on the same links. -/

noncomputable section

open Filter Topology Set Function
open scoped Matrix Matrix.L2OpNorm ComplexConjugate BigOperators
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1GaugeAdmissionU01
open WilsonCompare IndexTransport
open AffineLinks IndexFour
namespace LatticeLinks

variable {X : Type} (S : Sites X) (μ : Fin 4) (U : Links X)

variable {b : ℝ}

theorem ends (hb : b ∈ Icc (0:ℝ) 1) (h : Defect S U (b/96))
    (x : X) (i : Fin 4) (hi : i ≠ μ) (k : Fin 3) :
    gap (links S μ U ((x,k),i)) (U (x,i)) ≤ (k:ℝ)/3*(b/95) ∧
    gap (links S μ U ((x,k),i)) (upper S μ U x i) ≤ (1-(k:ℝ)/3)*(b/95) := by
  rw [beside S μ U hi]
  apply edges _ _ hb (height k)
  rw [upper_gap]
  exact (defect_iff S U).mp h x μ i

theorem edge_record (hb : b ∈ Icc (0:ℝ) 1) (h : Defect S U (b/96)) :
    Split S μ U (links S μ U) (b/95) where
  first x := by rw [on_axis]; rfl
  second x := by rw [on_axis]; rfl
  third x := by rw [on_axis]; rfl
  low x i hi k := (ends S μ U hb h x i hi k).1
  high x i hi k := by
    have bound := (ends S μ U hb h x i hi k).2
    rw [AffineLinks.gap,upper,carry_matrix] at bound
    exact bound

theorem line_step (hb : b ∈ Icc (0:ℝ) 1) (h : Defect S U (b/96))
    (x : X) (ν : Fin 4) {t s : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hs : s ∈ Icc (0:ℝ) 1)
    (diff : s-t = 1/3) :
    gap (line S μ U x ν t) (line S μ U x ν s) ≤ flat S U x μ ν / 3 + b/4608 := by
  have bd := (defect_iff S U).mp h x μ ν
  rw [← upper_gap] at bd ⊢
  exact vertical _ _ hb ht hs diff bd

end LatticeLinks

#print axioms LatticeLinks.ends
#print axioms LatticeLinks.edge_record
#print axioms LatticeLinks.line_step
