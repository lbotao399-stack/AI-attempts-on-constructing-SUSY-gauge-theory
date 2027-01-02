import ExactContacts.Finite

/-!
# One restriction for both tori

Use the smaller of the two lattice periods in sites. It tends to
infinity at each fixed period of A. For any fixed filtration level
both coefficient maps eventually agree with the unrestricted ones,
including all their test jets.
-/

noncomputable section
open Filter GoT LatticeGap LatticeGap.Xi LatticeDag.Symmetry LatticeDag.OneMap
open LatticeDag.Ordered LatticeDag.BoundsSplit LatticeCharacter Recon.Quarter OrderedIndex
open XuGap.ActualFiniteSU2OverlapU01
namespace ExactContacts

structure Box (tr : Trajectory) where
  d : ℝ
  pos : 0 < d
  lattice : ℕ → Geometry
  side : ∀ N, ((lattice N).n : ℝ) * tr.a N = d

namespace Box
variable {tr : Trajectory} (b : Box tr)

def width (i N : ℕ) : ℕ := min (tr.size i N) (b.lattice N).n

theorem width_pos (i N : ℕ) : 0 < b.width i N :=
  lt_min (lt_of_lt_of_le (by decide) (tr.lattice i N).lower)
    (lt_of_lt_of_le (by decide) (b.lattice N).lower)

theorem width_grows (i : ℕ) : Tendsto (b.width i) atTop atTop := by
  apply tendsto_atTop.2
  intro k
  have s : Tendsto (fun N => (k : ℝ) * tr.a N) atTop (nhds 0) := by
    simpa using tr.a_lim.const_mul (k : ℝ)
  filter_upwards [(tr.sites_unbounded i).eventually_ge_atTop k,
    s.eventually (gt_mem_nhds b.pos)] with N h g
  refine le_min (by exact_mod_cast h) ?_
  have t : (k : ℝ) < (b.lattice N).n := by
    apply lt_of_mul_lt_mul_right _ (tr.a_pos N).le
    rwa [b.side]
  exact (show k < (b.lattice N).n by exact_mod_cast t).le

def rows (R : Renormalization tr) := screened b.width (chosen R)

theorem rows_same (R : Renormalization tr) (k i : ℕ) :
    ∀ᶠ N in atTop, ∀ V ∈ Label.dim k, (b.rows R).ren i N V = (chosen R).ren i N V ∧
      (ordinary (b.rows R)).ren i N V = (ordinary (chosen R)).ren i N V :=
  screened_eventually _ (chosen_twice R) b.width_grows k i

theorem rows_ordinary (R : Renormalization tr) (i N : ℕ) (V : Label) :
    LocalAgreement (b.rows R) i N V :=
  screened_local b.width (chosen R) (min_le_left _ _) V

theorem rows_periodic (R : Renormalization tr) (i N : ℕ) (V : Label) (γ : List (Fin 4)) :
    screen (b.lattice N).n ((b.rows R).ren i N V γ) = (b.rows R).ren i N V γ :=
  screen_nested (min_le_right _ _) ((chosen R).ren i N V γ)

theorem rows_turn {R : Renormalization tr} (c : Covariant R) :
    Aligned (b.rows (halfTurnMean R)) :=
  screened_aligned _ (prepared_aligned c)

theorem rows_plus {R : Renormalization tr} {c : ℂ} {V : Label}
    (h : V.val = c • classicalZero.mkQ plusRaw) (i N : ℕ) (z : ℂ)
    (u : R.ren i N V = Finsupp.single [] (z • plusRaw)) :
    (b.rows (halfTurnMean R)).ren i N V = Finsupp.single [] (z • plusRaw) :=
  screened_plus _ _ _ (b.width_pos i N) _ _
    (chosen_plus _ _ _ _ (half_plus _ _ _ _ (phase_plus h) u))

end Box

variable {tr : Trajectory} (R : Renormalization tr) (z : ℕ → ℕ → Label → Test → ℂ)

theorem recover_scalar : plainScalar R (orderedScalar (ordinary R) z) = z := by
  have h := plain_ordered (ordinary R) z
  rwa [transform_ordinary] at h

theorem exact_ordinary (h : ∀ i N V, LocalAgreement R i N V) (i N : ℕ) (w : Word) :
    wordVal (ordinary R) z i N w = wordO R (orderedScalar (ordinary R) z) i N w := by
  simpa only [recover_scalar] using at_word_of_local R (orderedScalar (ordinary R) z)
    i N w (fun p _ => h i N p.1)

end ExactContacts
