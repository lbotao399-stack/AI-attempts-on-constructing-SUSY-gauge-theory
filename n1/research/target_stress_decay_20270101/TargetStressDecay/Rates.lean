import TargetStressDecay.Readings

/-! At any prescribed order, the norm bound at short energies and the long heat bound are equivalent. Constants may depend on the field family. -/

namespace TargetStressDecay
open Filter Topology
noncomputable section
open GoT GoT.PoincareRep GoT.Band
open scoped InnerProductSpace FourierTransform
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  (U : PoincareRep H)
  {κ : ℝ → GoT.Test}
local notation "Op" => H →L[ℂ] H
variable {ι : Type*} [Fintype ι] [Nonempty ι]

def Short (B : ℝ → ℝ) (k : ℕ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ E, 0 < E → E ≤ 1 → B E ≤ C * E^k

def Long (B : ℝ → ℝ) (k : ℕ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ r, 1 ≤ r → B r ≤ C / r^k

theorem long_of_short (sp : U.SpectrumIn forwardCone) (g : Recon.IsHeat κ)
    {F : ι → ℝ → Op} (h : ∀ i, Recon.PointForm U κ (F i)) {k : ℕ}
    (w : Short (spectral U F) k) : Long (height F) k := by
  obtain ⟨A,a,b⟩ := w
  obtain ⟨j,D,_,d⟩ := family_growth U sp g h
  obtain ⟨C,c,f⟩ := global_bound zero_lt_one a b d
  have t := decay_pos k (5+j)
  refine ⟨heatCost C k (5+j),by unfold heatCost; positivity,fun r s => height_le fun i => ?_⟩
  have p : 0 < r := by linarith
  have z := (insert (windows U) (coherent U sp g (h i)) (factors U sp g p le_rfl le_rfl)
    s c (fun x q => (le_height (fun l => slice U (F l)) i x).trans (f x q))).2
  rw [identity U sp g (h i) p] at z
  exact z

theorem short_iff_long (sp : U.SpectrumIn forwardCone) (g : Recon.IsHeat κ)
    {F : ι → ℝ → Op} (h : ∀ i, Recon.PointForm U κ (F i)) (k : ℕ) :
    Short (spectral U F) k ↔ Long (height F) k := by
  refine ⟨long_of_short U sp g h,?_⟩
  rintro ⟨A,a,b⟩
  refine ⟨Real.exp 2 * A,by positivity,fun E p q => ?_⟩
  exact (finite_time U sp g h p).trans ((mul_le_mul_of_nonneg_left
    (b _ ((one_le_div p).mpr q)) (Real.exp_pos _).le).trans_eq
      (by simp [div_eq_mul_inv,mul_assoc]))

theorem family_error (sp : U.SpectrumIn forwardCone) (g : Recon.IsHeat κ)
    {F : ι → ℝ → Op} (h : ∀ i, Recon.PointForm U κ (F i))
    {r E : ℝ} (p : 0 < r) (q : 0 < E) :
    height F r ≤ spectral U F E + 2 * Real.exp (-(r/2*E)) * height F (r/2) := by
  refine height_le fun i => ?_
  let Z := band U E * F i r * band U E
  have v : ‖Z‖ ≤ spectral U F E := by
    unfold Z
    rw [← heated U sp g (h i) p q]
    have w := heat_bound U sp g p
    exact (norm_cut_right w).trans ((norm_cut_left w).trans
      (le_height (fun l => slice U (F l)) i _))
  have t := projection_error U sp g (h i) p q
  calc
    _ = ‖Z + (F i r - Z)‖ := by congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add v (t.trans
      (mul_le_mul_of_nonneg_left (le_height _ _ _) (by positivity))))

end
end TargetStressDecay

#print axioms TargetStressDecay.Short
#print axioms TargetStressDecay.Long
#print axioms TargetStressDecay.long_of_short
#print axioms TargetStressDecay.short_iff_long
#print axioms TargetStressDecay.family_error
