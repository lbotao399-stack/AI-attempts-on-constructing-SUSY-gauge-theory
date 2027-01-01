import ExactContacts.Fit
import ExactContacts.Aligned
import ExactContacts.AllLevels

/-!
# Joint choice at two sizes

The integer used on the coefficients may be the minimum of the
two side lengths in sites. The projection is diagonal with entries
zero and one, so the same nonnegative bound works on every period.
-/

noncomputable section
open scoped Classical
open Filter GoT LatticeGap LatticeGap.Xi LatticeDag.Symmetry LatticeDag.OneMap
open LatticeDag.Ordered LatticeDag.BoundsSplit LatticeCharacter Recon.Quarter OrderedIndex
open SectorGap.LocalOrder SectorGap.LocalOrder.Jets
namespace ExactContacts

variable {tr : Trajectory} {R : Renormalization tr}

def screened (m : ℕ → ℕ → ℕ) (R : Renormalization tr) : Renormalization tr where
  ren i N := (Finsupp.mapRange.linearMap (screen (m i N))).comp (R.ren i N)
  ren_dim i N n V h γ := screen_polynomial _ (R.ren_dim i N n V h γ)
  ren_bound n V h γ l ε p := by
    obtain ⟨C,a⟩ := R.ren_bound n V h γ l ε p
    refine ⟨|C|,fun i N => ?_⟩
    change ‖coeffL l (screen (m i N) (R.ren i N V γ))‖ ≤ _
    rw [screen_coeff]
    split
    · exact (a i N).trans (mul_le_mul_of_nonneg_right (le_abs_self C)
        (Real.rpow_nonneg (tr.a_pos N).le _))
    rw [norm_zero]
    exact mul_nonneg (abs_nonneg _) (Real.rpow_nonneg (tr.a_pos N).le _)

variable (m : ℕ → ℕ → ℕ)

theorem screened_row (R : Renormalization tr) (i N : ℕ) (V : Label) (γ : List (Fin 4)) :
    (screened m R).ren i N V γ = screen (m i N) (R.ren i N V γ) := rfl

theorem screened_fixed (R : Renormalization tr) :
    chosen (screened m R) = screened m R :=
  (chosen_fixed _).mpr fun _ _ _ _ => screen_retained _ _

theorem screened_covariant (c : Covariant R) : Covariant (screened m R) := by
  constructor
  · intro μ V
    funext i N
    apply Finsupp.ext
    intro γ
    change (screened m R).ren i N (lrefl μ V) γ = sign μ γ • refl μ ((screened m R).ren i N V γ)
    rw [screened_row,coefficient_refl c,map_smul,screen_mirror,screened_row]
  · intro V
    funext i N
    apply Finsupp.ext
    intro γ
    change (screened m R).ren i N (lpar V) γ = par ((screened m R).ren i N V γ)
    rw [screened_row,coefficient_par c,screened_row]
    simp only [parity_reflections,screen_mirror]

theorem screened_aligned (a : Aligned R) : Aligned (screened m R) := by
  intro i N V γ
  rw [screened_row,← screen_chiral,a,screened_row]

theorem screened_quarter (c : QuarterCovariant R) : QuarterCovariant (screened m R) :=
  plane_rows c (fun i N => screen (m i N)) (screened_row m R)
    fun _ _ _ _ _ => screen_quarter _ _ _

theorem screened_same (h : chosen R = R) {i N k : ℕ} (e : k < 6 + 2*m i N)
    {V : Label} (b : V ∈ Label.dim k) :
    (screened m R).ren i N V = R.ren i N V :=
  Finsupp.ext fun γ => screen_fixed ((chosen_fixed R).mp h i N V γ)
    (R.ren_dim i N k V b γ).1 (lt_of_le_of_lt (Nat.sub_le _ _) e)

theorem screened_eventually (h : chosen R = R)
    (g : ∀ i, Tendsto (m i) atTop atTop) (k i : ℕ) :
    ∀ᶠ N in atTop, ∀ V ∈ Label.dim k, (screened m R).ren i N V = R.ren i N V ∧
      (ordinary (screened m R)).ren i N V = (ordinary R).ren i N V := by
  filter_upwards [(g i).eventually_ge_atTop k] with N b V p
  have a := screened_same m h (i := i) (N := N) (by omega) p
  exact ⟨a,Finsupp.ext fun γ => by rw [ordinary_row,a,ordinary_row]⟩

theorem screened_plus (i N : ℕ) (r : 0 < m i N) (V : Label) (c : ℂ)
    (e : R.ren i N V = Finsupp.single [] (c • plusRaw)) :
    (screened m R).ren i N V = Finsupp.single [] (c • plusRaw) := by
  have z : screen (m i N) plusRaw = plusRaw := screen_fixed
    (short_le (by decide : 6 ≤ 13) LatticeDag.NameList.plusRaw_dim.1)
    LatticeDag.NameList.plusRaw_dim.1 (by omega)
  apply Finsupp.ext
  intro γ
  rw [screened_row,e,Finsupp.single_apply]
  split <;> simp [z]

theorem screened_local (R : Renormalization tr) {i N : ℕ} (e : m i N ≤ tr.size i N)
    (V : Label) : LocalAgreement (screened m R) i N V :=
  fun U x γ => screen_site (tr.lattice i N).even U x (tr.a_pos N)
    (screen_nested e (R.ren i N V γ))

theorem every_word (R : Renormalization tr) (z : ℕ → ℕ → Label → Test → ℂ)
    {i N : ℕ} (e : m i N ≤ tr.size i N) (w : Word) :
    wordVal (ordinary (screened m R)) (plainScalar (screened m R) z) i N w =
      wordO (screened m R) z i N w :=
  at_word_of_local _ _ _ _ _ fun p _ => screened_local m R e p.1

end ExactContacts
