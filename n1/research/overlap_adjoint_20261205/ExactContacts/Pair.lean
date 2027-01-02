import ExactContacts.Mean
import ExactContacts.PlusCover
import ExactContacts.Tail

/-!
# From the A subtraction to the physical pair on P

Once the A chart covers the double period of P the contact numbers
are equal for every cutoff. The final statements retain the given
tests or the original quantifiers of the magnetic signal.
-/

noncomputable section
open Filter GoT LatticeGap LatticeGap.Xi MagneticVacuum LatticeDag.Xi
open XuGap.ActualFiniteSU2OverlapU01
namespace ExactContacts.Marked

variable {P : Programme} (X : Auxiliary P)

def boxOf : Box P.tr := ⟨X.d,X.d_pos,X.lattice,X.lattice_side⟩

theorem aligned_pair {i : ℕ} (h : 2*X.d ≤ P.tr.side i) : Matched X i := by
  intro N f s
  funext U
  rw [Auxiliary.plus,mean_number]
  have z := (boxOf X).plus_cover i N (X.Z i N) f U h (fun _ u => s u)
  refine z.trans ?_
  simp only [Box.plus,map_sum,map_smul,plus_periodic (P.tr.a_pos N) (X.lattice N).even,
    smear,atSite,boxOf]
  rfl

theorem eventually_matched : ∀ᶠ i in atTop, Matched X i :=
  (P.tr.side_lim.eventually_ge_atTop (2*X.d)).mono fun _ => aligned_pair X

theorem fixed_numerator {i : ℕ} (h : 2*X.d ≤ P.tr.side i) (N : ℕ) :
    pairInt X i N = (((X.Z i N * P.tr.a N)^2 * total X i N X.f X.g : ℝ) : ℂ) :=
  numerator_value N (aligned_pair X h) (original_profiles X)

theorem original_iff :
    TwistedPair X ↔ ∃ b : ℝ, 0 < b ∧ ∀ᶠ i in atTop, ∀ᶠ N in atTop,
      b * (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re ≤
        (X.Z i N * P.tr.a N)^2 * total X i N X.f X.g := by
  unfold TwistedPair
  refine exists_congr fun b => and_congr_right fun _ => eventually_congr ?_
  filter_upwards [P.tr.side_lim.eventually_ge_atTop (2*X.d)] with i h
  exact eventually_congr (.of_forall fun N => by
    rw [fixed_numerator X h N,Complex.ofReal_re,and_iff_right (original_pos X i N)])

theorem signal_iff_probe : Signal X ↔ ProbeMargin X :=
  probe_equivalence (eventually_matched X)

theorem signal_iff_tail : Signal X ↔ TailMargin X :=
  (compact_equivalence (eventually_matched X)).trans tail_iff_compact.symm

theorem pairs_iff_tail :
    (∀ f g : Test, SepP X.d [f,g] →
      ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, ‖X.pair i N f g‖ ≤ C) ↔ TailBound X :=
  (bounded_equivalence (eventually_matched X)).trans bounded_iff_compact.symm

end ExactContacts.Marked
