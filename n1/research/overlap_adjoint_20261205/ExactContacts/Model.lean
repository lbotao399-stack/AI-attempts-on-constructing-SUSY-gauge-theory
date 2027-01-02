import ExactContacts.Aligned
import ExactContacts.Bilinear
import ExactContacts.AllLevels
import WeightTurn.Bare

/-!
# Nonempty field data on every trajectory

This example exhibits a faithful choice for the algebraic requirements.
It makes no assertion about an interacting scaling limit of the bare map.
The ordinary coefficients of the example contain the inverse contact terms.
-/

noncomputable section
open LatticeGap LatticeGap.Xi LatticeDag.Symmetry LatticeDag.OneMap LatticeDag.NameList
open LatticeCharacter Recon.Quarter OrderedIndex SectorGap.LocalOrder
namespace ExactContacts

def canonical (tr : Trajectory) := WeightTurn.bare tr section_lift

theorem canonical_row (tr : Trajectory) (i N : ℕ) (V : Label) :
    (canonical tr).ren i N V = Finsupp.single [] (sectionMap V) := rfl

theorem canonical_quarter (tr : Trajectory) : QuarterCovariant (canonical tr) := by
  intro ρ σ h V
  funext i N
  apply Finsupp.ext
  intro γ
  let d := γ.map (Equiv.swap ρ σ)
  change (canonical tr).ren i N (lquarter ρ σ V) γ =
    sign σ d • quarter ρ σ ((canonical tr).ren i N V d)
  rw [canonical_row,canonical_row,section_quarter h]
  cases γ <;> simp [d,Finsupp.single_apply,sign]

theorem canonical_aligned (tr : Trajectory) : Aligned (canonical tr) :=
  WeightTurn.bare_aligned tr section_lift

theorem canonical_covariant (tr : Trajectory) : Covariant (canonical tr) :=
  WeightTurn.bare_covariant tr section_lift

theorem canonical_fixed (tr : Trajectory) : chosen (canonical tr) = canonical tr := by
  apply (chosen_fixed _).mpr
  intro i N V γ
  obtain ⟨k,e⟩ := exists_dim V
  rw [canonical_row,Finsupp.single_apply]
  split
  · exact grouped_le (section_fields e).2
  exact zero_mem _

theorem canonical_prepared (tr : Trajectory) : prepared (canonical tr) = canonical tr := by
  rw [prepared,half_fixed (canonical_aligned tr),canonical_fixed]

theorem canonical_plus (tr : Trajectory) (i N : ℕ) :
    (canonical tr).ren i N plusLabel = Finsupp.single [] plusRaw := by
  rw [canonical_row,section_plus]

theorem plain_canonical_plus (tr : Trajectory) (i N : ℕ) :
    (ordinary (canonical tr)).ren i N plusLabel = Finsupp.single [] plusRaw := by
  simpa only [one_smul] using ordinary_plus (canonical tr) i N plusLabel 1
    (by rw [one_smul,canonical_plus])

theorem canonical_faithful (tr : Trajectory) (i N : ℕ) :
    Function.Injective ((canonical tr).ren i N) := by
  intro V W h
  rw [canonical_row,canonical_row] at h
  exact section_lift.faithful (Finsupp.single_injective [] h)

theorem ordinary_faithful {tr : Trajectory} (R : Renormalization tr) (i N : ℕ) :
    Function.Injective ((ordinary R).ren i N) ↔ Function.Injective (R.ren i N) := by
  constructor
  · intro u V W h
    apply u
    exact Finsupp.ext fun γ => by rw [ordinary_row,h,ordinary_row]
  intro u V W h
  apply u
  exact Finsupp.ext fun γ => by
    rw [← transform_ordinary R,Wick.coefficients,h,Wick.coefficients]

theorem paired_fields (tr : Trajectory) :
    ∃ R : Renormalization tr, Covariant R ∧ QuarterCovariant R ∧ Aligned R ∧
      Covariant (ordinary R) ∧ QuarterCovariant (ordinary R) ∧
      (∀ i N, Function.Injective (R.ren i N) ∧ Function.Injective ((ordinary R).ren i N) ∧
        R.ren i N plusLabel = Finsupp.single [] plusRaw ∧
        (ordinary R).ren i N plusLabel = Finsupp.single [] plusRaw) ∧
      (∀ i N V, classicalZero.mkQ (R.ren i N V []) = V.val) ∧
      ∀ z G, LatticeDag.Ordered.ContactIsLower G (ordinary R) (plainScalar R z) R z := by
  refine ⟨canonical tr,canonical_covariant tr,canonical_quarter tr,canonical_aligned tr,
    ordinary_covariant (canonical_covariant tr),ordinary_quarter (canonical_quarter tr),
    fun i N => ⟨canonical_faithful tr i N,
      (ordinary_faithful _ _ _).mpr (canonical_faithful tr i N),canonical_plus tr i N,
      plain_canonical_plus tr i N⟩,?_,fun z => contact_all z (canonical_fixed tr)⟩
  intro i N V
  rw [canonical_row,Finsupp.single_eq_same,section_rep]

end ExactContacts
