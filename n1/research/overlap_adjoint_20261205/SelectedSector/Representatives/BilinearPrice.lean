import SelectedSector.WeightCost
import MassLift.Signs

/-! A single ordered coefficient in the plus polynomial gives the
necessary global bound. No division by a vacuum value is involved. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeDag.Symmetry LatticeDag.OneMap

open MassLift LatticeGap.Xi

theorem plus_coeff :
    coeff [(.gluino [] 1,0),(.gluino [] 0,0)] plusRaw = 1/2 := by
  let l : List Factor := [(.gluino [] 1,0),(.gluino [] 0,0)]
  have hw (u : List Factor) : coeffL l (word u) = if u = l then 1 else 0 :=
    coeff_word l u
  change coeffL l plusRaw = _
  rw [plus_expression,map_smul,map_sub]
  simp only [singletRaw,map_sum,hw]
  norm_num [Fin.sum_univ_three,l]

theorem plus_price {tr : Trajectory} {Z : ℕ → ℕ → ℝ}
    {R : Renormalization tr} {V : Label} (hV : V ∈ Label.dim 6)
    (h : ∀ i N, R.ren i N V = Finsupp.single [] ((Z i N : ℂ) • plusRaw)) :
    Subpower tr Z := by
  intro ε hε
  let l : List Factor := [(.gluino [] 1,0),(.gluino [] 0,0)]
  have hw : LatticeGap.wordWeight l = 6 := rfl
  obtain ⟨C,hC⟩ := R.ren_bound 6 V hV [] l ε hε
  refine ⟨2*C,fun i N => ?_⟩
  have b := hC i N
  rw [h,Finsupp.single_eq_same,coeff_smul,show coeff l plusRaw = _ from plus_coeff,
    norm_mul,Complex.norm_real,Real.norm_eq_abs,hw] at b
  norm_num [norm_div] at b
  linarith

#print axioms XuGap.SelectedSector.plus_coeff
#print axioms XuGap.SelectedSector.plus_price
end XuGap.SelectedSector
