import MagneticVacuum.Blocks

/-! A finite list of fixed separated tests can report a different winner at each lattice. -/

noncomputable section

open Filter Topology Function GoT LatticeGap LatticeGap.Xi
open LatticeDag LatticeDag.Xi
namespace MagneticVacuum
variable {P : Programme}

variable {X : Auxiliary P}

/-- Original undivided two-insertion integral, with arbitrary profiles. -/
def numerator (X : Auxiliary P) (i N : ℕ) (t : Test × Test) : ℂ :=
  Magnetic.integral (P.tr.β i N) 0 fun U => X.plus i N t.1 U * X.plus i N t.2 U

theorem numerator_pair (X : Auxiliary P) (i N : ℕ) :
    numerator X i N (X.f, X.g) = pairInt X i N := rfl

theorem numerator_norm (X : Auxiliary P) (i N : ℕ) (t : Test × Test) (b : ℝ) :
    b * (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re ≤ ‖numerator X i N t‖ ↔
      b ≤ ‖X.pair i N t.1 t.2‖ := by
  have vi := vacuum_real (n := X.size N) (P.tr.β i N)
  have hb := original_pos X i N
  have v : ((Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re : ℂ) =
      Magnetic.vacuum (X.size N) (P.tr.β i N) 0 := Complex.ext rfl (by simp [vi])
  change _ ↔ b ≤ ‖numerator X i N t / Magnetic.vacuum (X.size N) (P.tr.β i N) 0‖
  rw [norm_div, ← v, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg hb.le, le_div_iff₀ hb]

theorem signal_of_menu {A : Finset (Test × Test)} {b : ℝ} (hb : 0 < b)
    (sep : ∀ t ∈ A, SepP X.d [t.1, t.2])
    (h : Blocks fun i N => ∃ t ∈ A,
      b * (Magnetic.vacuum (X.size N) (P.tr.β i N) 0).re ≤ ‖numerator X i N t‖) :
    Signal X := by
  obtain ⟨p, c, hp, hc, hits⟩ := (rectangles_iff _).1 ((blocks_iff _).1 h)
  refine ⟨p,c,hp,hc,?_⟩
  intro q e hq he vanish
  have low := (Filter.eventually_all_finset A).2
    fun t ht => vanish t.1 t.2 (sep t ht) b hb
  obtain ⟨i, hlow, hhit⟩ := (low.and (hq.tendsto_atTop.eventually hits)).exists
  have low' := (Filter.eventually_all_finset A).2 hlow
  obtain ⟨N, small, t, ht, high⟩ := (low'.and (he.tendsto_atTop.eventually hhit)).exists
  exact (not_le.mpr (small t ht)) ((numerator_norm X _ _ t b).mp high)

end MagneticVacuum

#print axioms MagneticVacuum.numerator_pair
#print axioms MagneticVacuum.numerator_norm
#print axioms MagneticVacuum.signal_of_menu
