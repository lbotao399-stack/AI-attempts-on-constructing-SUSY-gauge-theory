import SelectedSector.SmallCellBound
import SelectedSector.PairTests

/-! Return to the two original tests after applying the unit-word bound. The only loss is the product of their two seminorm bounds. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped BigOperators ComplexConjugate
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000

open GoT LatticeGap LatticeDag.BoundsSplit LatticeDag.Energy
variable {fam : CouplingFamily} {S : Disk fam} {x H r e : ℝ} {i N : ℕ} {c : ℕ → ℕ}

variable {j l q : ℕ} {D : Notes (fam.tr x)} {M K b : ℝ}

theorem SmallCell.pair (A : SmallCell S D i q c K) (mesh : Lattices fam j l)
    (hc : StrictMono c) (lim : LimitsAt S x i c H r e) (hm : 0 ≤ M) (hb : 0 ≤ H+M)
    {V W : Label} {f g : Test} (hv : V ∈ A.labels) (hw : W ∈ A.labels)
    (hf : tsupport f ⊆ cell (smallSide q) A.margin 0)
    (hg : tsupport g ⊆ cell (smallSide q) A.margin 0)
    (dist : Sep A.margin (V,f) (W,g))
    (hp : 0 < b) (h1 : ∀ t ≤ A.order, SchwartzMap.seminorm ℂ 0 t f ≤ b)
    (h2 : ∀ t ≤ A.order, SchwartzMap.seminorm ℂ 0 t g ≤ b) :
    ∀ᶠ n in atTop, ‖wordVal D.R D.z i (c n) [(V,f),(W,g)]‖ ≤
      b^2*((K+1)*cellFactor q H M) := by
  let z := (b:ℂ)⁻¹
  have unit : UnitWord A.labels 2 A.order A.margin (cell (smallSide q) A.margin 0)
      [(V,z • f),(W,z • g)] := by
    refine ⟨le_rfl,?_,?_,?_,?_⟩
    · simp [hv,hw]
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro p (rfl|rfl)
      · exact (test_sub f z).trans hf
      · exact (test_sub g z).trans hg
    · simp only [List.mem_cons,List.not_mem_nil,or_false]
      rintro p (rfl|rfl) t ht
      · exact test_shrink hp (h1 t ht)
      · exact test_shrink hp (h2 t ht)
    · simp [List.pairwise_cons]
      exact fun x hx y hy => dist x (test_sub f z hx) y (test_sub g z hy)
  filter_upwards [A.single mesh hc lim hm hb unit] with n hn
  rw [pair_smul A.conventions,norm_mul,norm_pow,show z = (b:ℂ)⁻¹ from rfl,
    norm_inv,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,inv_pow,inv_mul_le_iff₀
      (pow_pos hp _)] at hn
  exact hn

#print axioms XuGap.SelectedSector.SmallCell.pair
end XuGap.SelectedSector
