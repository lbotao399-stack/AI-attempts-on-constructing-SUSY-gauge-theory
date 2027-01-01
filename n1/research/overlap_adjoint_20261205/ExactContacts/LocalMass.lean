import ExactContacts.Regions

/-!
# Comparing separated regions with the physical plus pair

The upper bound needs the two zeroth seminorms only. The lower
bound uses real smooth plateaux in disjoint torus neighbourhoods.
-/

noncomputable section
open GoT LatticeGap LatticeGap.Xi
open scoped ComplexOrder
namespace ExactContacts.Marked

variable {P : Programme} (X : Auxiliary P) (i N : ℕ)

def localMass (K : Set (E4 × E4)) :=
  ∑ p : Pairs (X.size N), K.indicator (fun _ => atom X i N p) (locations X N p)

theorem local_nonneg (K : Set (E4 × E4)) : 0 ≤ localMass X i N K :=
  Finset.sum_nonneg fun p _ => Set.indicator_nonneg (fun _ _ => atom_nonneg X i N p) _

theorem local_mono {U V : Set (E4 × E4)} (s : U ⊆ V) :
    localMass X i N U ≤ localMass X i N V :=
  Finset.sum_le_sum fun p _ => Set.indicator_le_indicator_of_subset s (fun _ => atom_nonneg X i N p) _

variable {X i} {f g : Test} {K L : Set E4}

theorem measure_upper (h : Matched X i) (s : SepP X.d [f,g])
    {A B : ℝ} (a : 0 ≤ A) (p : ∀ x, ‖f x‖ ≤ A) (q : ∀ y, ‖g y‖ ≤ B) :
    ‖X.pair i N f g‖ ≤ A * B * localMass X i N (tsupport f ×ˢ tsupport g) := by
  rw [pair_atoms N h s,localMass,Finset.mul_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum (fun k _ => ?_))
  have r := atom_nonneg X i N k
  rw [norm_mul,norm_mul,Complex.norm_of_nonneg r]
  by_cases m : locations X N k ∈ tsupport f ×ˢ tsupport g
  · rw [Set.indicator_of_mem m]
    exact mul_le_mul_of_nonneg_right (mul_le_mul (p _) (q _) (norm_nonneg _) a) r
  rw [Set.indicator_of_not_mem m,mul_zero]
  have t : f (locations X N k).1 = 0 ∨ g (locations X N k).2 = 0 := by
    by_contra! e
    exact m (Set.mk_mem_prod (subset_tsupport f e.1) (subset_tsupport g e.2))
  rcases t with t|t <;> simp [t]

theorem measure_norm (h : Matched X i) (s : SepP X.d [f,g]) :
    ‖X.pair i N f g‖ ≤ SchwartzMap.seminorm ℂ 0 0 f * SchwartzMap.seminorm ℂ 0 0 g *
      localMass X i N (tsupport f ×ˢ tsupport g) :=
  measure_upper N h s (apply_nonneg _ _)
    (SchwartzMap.norm_le_seminorm ℂ f) (SchwartzMap.norm_le_seminorm ℂ g)

theorem measure_lower (h : Matched X i) (t : Profiles X.d f g)
    (u : ∀ x ∈ K, f x = 1) (v : ∀ y ∈ L, g y = 1) :
    localMass X i N (K ×ˢ L) ≤ (X.pair i N f g).re := by
  rw [pair_real_atoms N h t]
  refine Finset.sum_le_sum fun p _ => ?_
  by_cases a : locations X N p ∈ K ×ˢ L
  · rw [Set.indicator_of_mem a,u _ a.1,v _ a.2,Complex.one_re,one_mul,one_mul]
  rw [Set.indicator_of_not_mem a]
  exact mul_nonneg (mul_nonneg (Complex.nonneg_iff.mp (t.left _)).1
    (Complex.nonneg_iff.mp (t.right _)).1) (atom_nonneg _ _ _ _)

end ExactContacts.Marked
