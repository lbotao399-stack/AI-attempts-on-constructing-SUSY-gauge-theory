import SelectedSector.CurrentSpacing

/-! Use a cell side 1/(2·3^q) at every period. The lower cutoff depends on q alone. The half-count on each axis is 3^(i+q). -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open GoT LatticeGap LatticeDag.BoundsSplit LatticeDag.Energy
variable {fam : CouplingFamily} {S : Disk fam} {x H r e : ℝ} {i N : ℕ} {c : ℕ → ℕ}

def smallSide (q : ℕ) := 1 / (2 * (3:ℝ)^q)

theorem smallSide_pos (q : ℕ) : 0 < smallSide q := by
  unfold smallSide
  positivity

theorem smallSide_eventually {η : ℝ} (hη : 0 < η) :
    ∀ᶠ q in atTop, 2*(smallSide q)^4 ≤ η := by
  have lim : Tendsto smallSide atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<3)).const_mul_atTop (by norm_num))
  have h := (lim.pow 4).const_mul (2:ℝ)
  simpa using h.eventually (ge_mem_nhds (by simpa using hη : (2:ℝ)*0^4 < η))

variable {j l : ℕ} (mesh : Lattices fam j l)
include mesh

theorem smallSide_period (x : ℝ) (i q : ℕ) :
    (fam.tr x).side i = 2 * ((3^(i+q) : ℕ):ℝ) * smallSide q := by
  rw [fam.side_common x fam.lo,mesh.side,smallSide]
  push_cast
  rw [pow_add]
  field_simp
  ring

theorem smallSide_sites (x : ℝ) (q : ℕ) :
    ∀ᶠ N in atTop, ∃ m : ℕ, smallSide q = m * (fam.tr x).a N := by
  filter_upwards [eventually_ge_atTop q] with N hn
  have le : q ≤ j+l*N := hn.trans ((Nat.le_mul_of_pos_left N mesh.pos).trans (Nat.le_add_left _ _))
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le le
  refine ⟨16*3^t, ?_⟩
  rw [fam.a_common x fam.lo,mesh.spacing,smallSide,mul_assoc (32:ℝ),←pow_add, ht,pow_add]
  push_cast
  field_simp
  ring

#print axioms XuGap.SelectedSector.smallSide
#print axioms XuGap.SelectedSector.smallSide_pos
#print axioms XuGap.SelectedSector.smallSide_eventually
#print axioms XuGap.SelectedSector.smallSide_period
#print axioms XuGap.SelectedSector.smallSide_sites
end XuGap.SelectedSector
