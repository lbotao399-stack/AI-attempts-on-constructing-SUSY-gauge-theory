import WeightTurn.Functional
import WeightTurn.Scalar
import WeightTurn.Bare
import WeightTurn.Reversal
import OrderedIndex.Family

/-! A rank-one allowed lower-weight change. The test-function derivative list is empty. Its support in input weights is exactly eight. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix ContDiff
open LatticeGap LatticeDag LatticeDag.Symmetry
open LatticeCharacter Recon.Quarter
namespace WeightTurn

open LatticeDag.OneMap OrderedIndex

def scalarRow : Fam := fun _ _ => Finsupp.single [] density

theorem scalar_good (tr : Trajectory) {n : ℕ} (e : 6 ≤ n) : OneMap.Good tr n scalarRow := by
  have m := LatticeGap.polyDim_mono e density_mem
  constructor
  · intro i N γ
    by_cases h : γ = []
    · subst γ;simp [scalarRow,m]
    · rw [scalarRow,Finsupp.single_eq_of_ne (Ne.symm h)]; exact zero_mem _
  intro γ l ε he
  by_cases h : γ = []
  · subst γ
    simpa only [scalarRow,Finsupp.single_eq_same,List.length_nil,Nat.cast_zero,
      mul_zero,sub_zero,forall_const] using price tr m l he
  refine ⟨0,fun i N => ?_⟩
  rw [scalarRow,Finsupp.single_eq_of_ne (Ne.symm h),show coeff l 0 = 0 from map_zero (coeffL l)]
  simp

theorem scalar_fixed (a : Fin 4) : frefl a scalarRow = scalarRow := by
  funext i N
  ext1 γ
  rw [frefl_apply]
  by_cases h : γ = []
  · subst γ;simp [scalarRow,density_reflect,Symmetry.sign]
  · simp [scalarRow,Finsupp.single_eq_of_ne (Ne.symm h)]

theorem scalar_move : familyQuarter scalarRow = -scalarRow := by
  funext i N
  ext1 γ
  rw [family_at]
  by_cases h : γ = []
  · subst γ;simp [scalarRow,density_phase]
  · simp [scalarRow,Finsupp.single_eq_of_ne (Ne.symm h)]

variable {tr : Trajectory}

theorem change (R : Renormalization tr) (r : Covariant R) :
    ∃ S : Renormalization tr, Covariant S ∧
      (∀ V, part 8 V = 0 → fam S V = fam R V) ∧
      (∀ V, ∃ z : ℂ, fam S V = fam R V + z • scalarRow) ∧
      fam S plaquette = fam R plaquette + scalarRow := by
  obtain ⟨b,one,s,_,b8⟩ := fixed_functional
  have g : IsRen tr (fam R + b.smulRight scalarRow) := by
    intro n V p
    change OneMap.Good tr n (fam R V + b V • scalarRow)
    by_cases e : 6 ≤ n
    · exact (isRen_fam R n V p).add ((scalar_good tr e).smul _)
    · rw [← b8 V,part_zero p (by omega : n < 8),map_zero,zero_smul,add_zero]
      exact isRen_fam R n V p
  obtain ⟨S,w⟩ := g.exists_ren
  have q (V : Label) : fam S V = fam R V + b V • scalarRow := LinearMap.congr_fun w V
  refine ⟨S,reflect_iff.mpr ?_,?_,fun V => ⟨_,q V⟩,by rw [q,one,one_smul]⟩
  · intro i N a V γ
    have f : fam S (lrefl a V) = frefl a (fam S V) := by
      rw [q,q,map_add,map_smulₛₗ,s,scalar_fixed,r.refl];rfl
    exact congrArg (fun F : Fam => F i N γ) f
  · intro V e
    rw [q,←b8 V,e,map_zero,zero_smul,add_zero]

end WeightTurn

#print axioms WeightTurn.scalar_good
#print axioms WeightTurn.scalar_fixed
#print axioms WeightTurn.scalar_move
#print axioms WeightTurn.change
