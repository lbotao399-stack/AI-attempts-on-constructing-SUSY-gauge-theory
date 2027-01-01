import SectorGap.ReverseRows
import SectorGap.DipoleJoint

/-!
# One reversed fit on a finite table

Eliminate the real multiplier by the same regularization as
in Dipole. In particular, a zero limiting column retains the
entire target norm as its cost.
-/

noncomputable section
open GoT GoT.Theory LatticeGap LatticeDag LatticeDag.FieldNodes
namespace SectorGap.ReverseWard
open Dipole
open Filter
open scoped Topology

def cost (o : Ops) (n : Names) (k : ℕ) (K : Form) (δ : ℝ) : ℝ :=
  loss K (target o n k) (column n k) (realFit K (target o n k) (column n k) δ)

variable {S : Schwinger} {G : Points} {o : Ops} {M : Mixture}
variable (H : Model S G o M) (n : Names) (k : ℕ)
include H

theorem nonneg : 0 ≤ cost o n k (kernel G o) 0 :=
  H.loss_nonneg _ _ _

theorem zero : cost o n k (kernel G o) 0 = 0 ↔ ∃ b, Table o n M k b := by
  constructor
  · intro h
    exact ⟨_,(H.loss_zero _ _ _).mp h⟩
  rintro ⟨b,u⟩
  exact H.real_solution u

theorem last :
    Tendsto (fun t => cost o n k (kernel G o) (Profiles.width t)) atTop
      (𝓝 (cost o n k (kernel G o) 0)) := by
  have a := (Complex.continuous_ofReal.tendsto _).comp
    (H.real_last (target o n k) (column n k))
  have w : Tendsto Profiles.width atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  exact loss_limit tendsto_const_nhds _ _ (a.comp w)

omit H in
theorem limit {α : Type} {F : Filter α} {K : Form} {f : α → Form}
    (h : Tendsto f F (𝓝 K)) {δ : ℝ} (p : 0 < δ) :
    Tendsto (fun i => cost o n k (f i) δ) F (𝓝 (cost o n k K δ)) := by
  have w : weight K (column n k) δ ≠ 0 := (add_pos_of_nonneg_of_pos (le_max_left 0 _) p).ne'
  have a := real_limit h (target o n k) (column n k) tendsto_const_nhds w
  exact loss_limit h _ _ ((Complex.continuous_ofReal.tendsto _).comp a)

end SectorGap.ReverseWard

#print axioms SectorGap.ReverseWard.nonneg
#print axioms SectorGap.ReverseWard.zero
#print axioms SectorGap.ReverseWard.last
#print axioms SectorGap.ReverseWard.limit
