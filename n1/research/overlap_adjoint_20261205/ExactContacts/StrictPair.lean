import ExactContacts.PhysicalPatch
import ExactContacts.PhysicalWitness
import ExactContacts.SectorRatio

/-!
# Strict positivity for every physical nonnegative separated pair

The cutoff onset depends on the two tests and the magnetic side,
not on the large period i. The strictly positive price below still
depends on both i and N.
-/

noncomputable section
open scoped InnerProductSpace Matrix ComplexConjugate ContDiff
open XuGap.ActualFiniteSU2OverlapU01 XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
open LatticeGap LatticeGap.Xi XuGap.MagneticGrid XuGap.MagneticFock947
namespace ExactContacts.Marked

variable {n : ℕ} [NeZero n]

open MeasureTheory Filter Topology

variable {P : Programme} (X : Xi.Auxiliary P) {f g : GoT.Test}

theorem size_tends : Tendsto X.size atTop atTop :=
  tendsto_atTop_mono (fun _ => min_le_right _ _) ((boxOf X).width_grows 0)

theorem price_onset (p : PatchChoice) (t : Profiles X.d f g) (a : f ≠ 0) (b : g ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ ∃ M : ℕ, 0 < M ∧ ∀ᶠ N in atTop, ∀ i : ℕ,
      (0 < patchMass X p M R i N ∧
        patchMass X p M R i N ≤ (X.Z i N * P.tr.a N)^2 * total X i N f g) ∧
      (2*X.d ≤ P.tr.side i → 0 < patchRatio X p M R i N ∧
        patchRatio X p M R i N ≤ (X.pair i N f g).re ∧ (X.pair i N f g).im = 0) := by
  obtain ⟨R,w⟩ := folded_lower X.d_pos t a b
  obtain ⟨M,m,v⟩ := even_accuracy p.s (folded X.d f) (folded X.d g) (half_pos w.1)
  refine ⟨R,w.1,M,m,?_⟩
  filter_upwards [(size_tends X).eventually v] with N z
  have q := z (X.lattice N).even
  exact fun i => ⟨⟨patch_positive p i N m X w.1,integral_floor p i N t w m q⟩,
    physical_floor p i N t w m q⟩

theorem strict_pair (t : Profiles X.d f g) (a : f ≠ 0) (b : g ≠ 0) :
    ∀ᶠ N in atTop, ∀ i : ℕ, (event X i N f g).Nonempty ∧
      (¬ markedLaw X i N f g ≪ vacuumLaw (X.size N) (P.tr.β i N)) ∧
      (2*X.d ≤ P.tr.side i → 0 < (X.pair i N f g).re ∧ (X.pair i N f g).im = 0) := by
  obtain ⟨p⟩ := patch_choice
  obtain ⟨_,_,_,_,w⟩ := price_onset X p t a b
  filter_upwards [w] with N v
  intro i
  obtain ⟨⟨h,k⟩,d⟩ := v i
  have e := (total_pos_iff i N t).mp ((mul_pos_iff_of_pos_left (scale_pos X i N)).mp (h.trans_le k))
  refine ⟨e,(no_reweight i N t).mpr e,fun r => ?_⟩
  obtain ⟨u,j,g⟩ := d r
  exact ⟨u.trans_le j,g⟩

theorem original_positive :
    ∀ᶠ N in atTop, ∀ i : ℕ, 2*X.d ≤ P.tr.side i →
      0 < (X.pair i N X.f X.g).re ∧ (X.pair i N X.f X.g).im = 0 := by
  have a : X.f ≠ 0 := fun z => X.f_int (by simp [z])
  have b : X.g ≠ 0 := fun z => X.g_int (by simp [z])
  exact (strict_pair X (original_profiles X) a b).mono fun _ h i => (h i).2.2

end ExactContacts.Marked
