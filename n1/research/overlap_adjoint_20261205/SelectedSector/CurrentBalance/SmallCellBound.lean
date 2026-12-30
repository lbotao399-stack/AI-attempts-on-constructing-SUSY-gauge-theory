import SelectedSector.CellNumerator
import SelectedSector.CellShift

/-! Bound one local reading by the price of a single cell. Only the one- and two-field sector of the filled torus is requested in each cell. The scalar subtraction on the chosen reflection orbits is zero. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open GoT LatticeGap LatticeDag.BoundsSplit LatticeDag.Energy
variable {fam : CouplingFamily} {S : Disk fam} {x H r e : ℝ} {i N : ℕ} {c : ℕ → ℕ}

structure SmallCell {fam : CouplingFamily} (S : Disk fam) {x : ℝ}
    (D : Notes (fam.tr x)) (i q : ℕ) (c : ℕ → ℕ) (K : ℝ) where
  labels : Finset Label
  order : ℕ
  margin : ℝ
  pos : 0 < margin
  conventions : Conventions D
  generators : ∀ V ∈ labels, V ∈ D.G
  orbit : ∀ μ, ∀ V ∈ labels, D.θ μ V ∈ labels
  scalar : ∀ V ∈ labels, ∀ N f, D.z i N V f = 0
  plane : pairedPlane D i margin c
  one : 1 ≤ K
  numerator : ∀ w, Filled labels 2 order margin (smallSide q) margin (grid (3^(i+q))) w →
    ∀ᶠ n in atTop, ‖wordInt D.R D.z i (c n) w‖ ≤
      Real.exp (S.w x i (c n)) * K ^ (2*3^(i+q))^4

variable {j l q : ℕ} {D : Notes (fam.tr x)} {M K : ℝ}

def cellFactor (q : ℕ) (H M : ℝ) := Real.exp ((H+M+1)*smallSide q^4)

theorem cellFactor_one (hb : 0 ≤ H+M) (q : ℕ) : 1 ≤ cellFactor q H M :=
  Real.one_le_exp (mul_nonneg (by linarith) (by positivity))

theorem SmallCell.single (A : SmallCell S D i q c K) (mesh : Lattices fam j l)
    (hc : StrictMono c) (lim : LimitsAt S x i c H r e) (hm : 0 ≤ M) (hb : 0 ≤ H+M)
    {w : Word} (hw : UnitWord A.labels 2 A.order A.margin (cell (smallSide q) A.margin 0) w) :
    ∀ᶠ n in atTop, ‖wordVal D.R D.z i (c n) w‖ ≤ (K+1)*cellFactor q H M := by
  have hf := cellFactor_one hb q
  have full := fun v h => cell_division (q := q) mesh lim (show H < H+M+1 by linarith)
    (zero_le_one.trans A.one) (A.numerator v h)
  have h := cell_selected A.conventions (smallSide_moves mesh hc A.pos A.scalar)
    A.plane A.generators A.orbit (smallSide_pos q) A.pos
    (show 1 ≤ 3^(i+q) by exact Nat.one_le_pow _ _ (by decide))
    (smallSide_period mesh x i q) (one_le_mul_of_one_le_of_one_le A.one hf)
    full hw one_pos
  filter_upwards [h] with n hn
  rw [add_mul,one_mul]
  exact hn.trans (add_le_add_left hf _)

#print axioms XuGap.SelectedSector.SmallCell
#print axioms XuGap.SelectedSector.cellFactor
#print axioms XuGap.SelectedSector.cellFactor_one
#print axioms XuGap.SelectedSector.SmallCell.single
end XuGap.SelectedSector
