import SelectedSector.AlternateCost

/-! Change a covariant prescription only on the projected dimension-three
component. Higher-dimensional counterterms on its complement are retained. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeDag.Symmetry LatticeDag.OneMap

variable {tr : Trajectory} {R S : Renormalization tr}

/-- The difference has one derivative slot (the empty slot) and
vanishes already as a classical dimension-three polynomial. -/
structure LowReplacement (R S : Renormalization tr) : Prop where
  same : ∀ i N V, ∃ P ∈ polyDim 6, classicalZero.mkQ P = 0 ∧
    S.ren i N V - R.ren i N V = Finsupp.single [] P
  low : ∀ i N, ∀ V ∈ Label.dim 6, S.ren i N V = Finsupp.single [] (alternate (R.ren i N V []))

theorem alternateFamily_single (R : Renormalization tr) {V : Label} (h : V ∈ Label.dim 6)
    (i N : ℕ) : alternateFamily (fam R V) i N =
      Finsupp.single [] (alternate (R.ren i N V [])) := by
  ext1 γ
  rw [alternateFamily_apply]
  change alternate (R.ren i N V γ) = _
  by_cases e : γ = []
  · subst γ; rw [Finsupp.single_eq_same]
  · rw [Finsupp.single_eq_of_ne (Ne.symm e),MassLift.no_derivatives R h i N γ e,map_zero]

theorem replace_low (hR : Covariant R) :
    ∃ S : Renormalization tr, Covariant S ∧ LowReplacement R S := by
  obtain ⟨p,⟨mem,idOn⟩,pr,pp⟩ := exists_proj 6
  have pd (n : ℕ) (V : Label) (hV : V ∈ Label.dim n) : p V ∈ Label.dim n := by
    rcases le_total 6 n with h|h
    · exact LatticeDag.OneMap.dim_mono h (mem V)
    · rwa [idOn V (LatticeDag.OneMap.dim_mono h hV)]
  let M := (fam R ∘ₗ (LinearMap.id - p)) + alternateFamily ∘ₗ fam R ∘ₗ p
  have good : IsRen tr M := fun n V hV =>
    (isRen_fam R n _ (sub_mem hV (pd n V hV))).add
      (alternate_cost (isRen_fam R n _ (pd n V hV)) (isRen_fam R 6 _ (mem V)))
  obtain ⟨S,hS⟩ := good.exists_ren
  have value (V : Label) : fam S V = fam R (V - p V) + alternateFamily (fam R (p V)) := by
    rw [hS]; rfl
  refine ⟨S,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · intro μ V
    rw [value,value,pr,← map_sub,hR.refl,hR.refl,alternateFamily_refl,map_add]
  · intro V
    rw [value,value,pp,← map_sub,hR.par,hR.par,alternateFamily_par,map_add]
  · intro i N V
    have a : R.ren i N (p V) [] ∈ polyDim 6 := R.ren_dim i N 6 _ (mem V) []
    have b := alternate_six a
    refine ⟨_,sub_mem b.1 a,by rw [map_sub,b.2,sub_self],?_⟩
    change fam S V i N - fam R V i N = _
    rw [value,map_sub,Pi.add_apply,Pi.add_apply,Pi.sub_apply,Pi.sub_apply,
      alternateFamily_single R (mem V),Finsupp.single_sub]
    change R.ren i N V - R.ren i N (p V) + _ - R.ren i N V = _
    rw [MassLift.one_term R (mem V) i N]
    simp only [Finsupp.single_eq_same]
    abel
  · intro i N V hV
    change fam S V i N = _
    rw [value,idOn V hV,sub_self,map_zero,zero_add,alternateFamily_single R hV]

#print axioms XuGap.SelectedSector.LowReplacement
#print axioms XuGap.SelectedSector.alternateFamily_single
#print axioms XuGap.SelectedSector.replace_low
end XuGap.SelectedSector
