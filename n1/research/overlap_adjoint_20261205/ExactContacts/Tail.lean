import ExactContacts.BaseComparison
import ExactContacts.CompactMargin

/-!
# Exact lower and upper criteria with no test functions

Only the distance between the two periodic sites, the nine
coloured insertions, the true divisor, Z and the spacing occur.
No density or estimate depends on the selected test profiles.
-/

noncomputable section
open Filter GoT LatticeGap LatticeGap.Xi MagneticVacuum
namespace ExactContacts.Marked

variable {P : Programme} {X : Auxiliary P}

def TailMargin (X : Auxiliary P) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∃ b : ℝ, 0 < b ∧ Rectangles fun i N =>
    b * (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re ≤
      (X.Z i N * P.tr.a N)^2 * undividedTail (n:=X.size N) (P.tr.β i N) r

theorem tail_iff_compact : TailMargin X ↔ CompactMargin X := by
  constructor
  · rintro ⟨r,p,b,u,m,h,t⟩
    refine ⟨interiorBand X.d r,band_compact _ _,band_in X.d_pos p,b,u,m,h,fun k n => ?_⟩
    obtain ⟨N,a,z⟩ := t k n
    exact ⟨N,a,fun j l => ((away_lower_iff X _ _ _ _).mpr (z j l)).trans
      (band_lower _ _ _ _)⟩
  rintro ⟨K,c,s,b,u,m,h,t⟩
  obtain ⟨r,p,q⟩ := positive_radius X.d_pos c s
  refine ⟨r,p,b/256,by positivity,m,h,fun k n => ?_⟩
  obtain ⟨N,a,z⟩ := t k n
  refine ⟨N,a,fun j l => (away_lower_iff X _ _ _ _).mp ?_⟩
  exact (div_le_iff₀' (by norm_num : (0:ℝ)<256)).mpr
    ((z j l).trans (local_upper X _ _ q))

def TailBound (X : Auxiliary P) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop,
    (X.Z i N * P.tr.a N)^2 * undividedTail (n:=X.size N) (P.tr.β i N) r ≤
      C * (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re

theorem bounded_iff_compact : TailBound X ↔
    ∀ K : Set (E4 × E4), IsCompact K → K ⊆ interiorPairs X.d →
      ∃ C : ℝ, ∀ᶠ i in atTop, ∀ᶠ N in atTop, localMass X i N K ≤ C := by
  constructor
  · intro h K c s
    obtain ⟨r,p,q⟩ := positive_radius X.d_pos c s
    obtain ⟨C,w⟩ := h r p
    refine ⟨256*C,w.mono fun i v => v.mono fun N z => ?_⟩
    refine (local_upper X i N q).trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [away_formula,div_le_iff₀ (original_pos X i N)]
    exact z
  intro h r p
  obtain ⟨C,w⟩ := h _ (band_compact _ _) (band_in X.d_pos p)
  refine ⟨C,w.mono fun i v => v.mono fun N z => ?_⟩
  have q := (band_lower X i N r).trans z
  rwa [away_formula,div_le_iff₀ (original_pos X i N)] at q

end ExactContacts.Marked
