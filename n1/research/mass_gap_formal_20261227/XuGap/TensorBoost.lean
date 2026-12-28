import XuGap.CovariantRows

/-!
# Vacuum spectral weight of a rank-three tensor on a boosted band

Use full tensor indices, before reducing by hook symmetries. The sign
on the mixed entries may be chosen for the covariant or contravariant
convention. The growth exponent is three in either convention.
-/
noncomputable section
open MeasureTheory Real Filter Topology Set
open scoped ENNReal InnerProductSpace
namespace XuGap

abbrev TensorIndex := Fin 4 × Fin 4 × Fin 4

def skyComponent (u : Spatial) (i : Fin 4) : ℝ := Fin.cases 0 (fun j => u j) i

theorem skyComponent_bound {u : Spatial} (h : ‖u‖ = 1) (i : Fin 4) :
    |skyComponent u i| ≤ 1 := by
  cases i using Fin.cases
  · simp [skyComponent]
  · rename_i j
    exact (spatial_abs u j).trans_eq h

def boostEntry (n : ℕ) (u : Spatial) (sign : ℝ) (i j : Fin 4) : ℝ :=
  let c := ((n:ℝ)+(n:ℝ)⁻¹)/2
  let s := ((n:ℝ)-(n:ℝ)⁻¹)/2
  if i = 0 then
    if j = 0 then c else sign * s * skyComponent u j
  else if j = 0 then sign * s * skyComponent u i
  else (if i = j then 1 else 0) + (c-1)*skyComponent u i*skyComponent u j

theorem boostEntry_bound {n : ℕ} (hn : 0 < n) {u : Spatial} (hu : ‖u‖ = 1)
    {sign : ℝ} (hs : |sign| = 1) (i j : Fin 4) : |boostEntry n u sign i j| ≤ (n:ℝ) := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < (n:ℝ) := by positivity
  have hi := inv_le_one_of_one_le₀ h
  let c := ((n:ℝ)+(n:ℝ)⁻¹)/2
  let s := ((n:ℝ)-(n:ℝ)⁻¹)/2
  have cs : 1 ≤ c := by
    have h' := div_nonneg (sq_nonneg ((n:ℝ)-1)) hp.le
    have eq : ((n:ℝ)-1)^2/(n:ℝ) = (n:ℝ)+(n:ℝ)⁻¹-2 := by field_simp; ring
    rw [eq] at h'
    unfold c
    linarith
  have cb : c ≤ n := by unfold c; linarith
  have sb : |s| ≤ (n:ℝ) := by
    unfold s
    rw [abs_le]
    constructor <;> linarith [inv_nonneg.mpr hp.le]
  have sc (k : Fin 4) : |sign*s*skyComponent u k| ≤ (n:ℝ) := by
    rw [abs_mul,abs_mul,hs,one_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (skyComponent_bound hu k)).trans sb
  unfold boostEntry
  dsimp only
  split
  · split
    · exact (abs_of_pos (zero_lt_one.trans_le cs)).trans_le cb
    exact sc j
  split
  · exact sc i
  refine (abs_add_le _ _).trans ?_
  have hi' : |(if i = j then (1:ℝ) else 0)| ≤ 1 := by split <;> norm_num
  rw [abs_mul,abs_mul,abs_of_nonneg (sub_nonneg.mpr cs)]
  have a := mul_le_of_le_one_right (sub_nonneg.mpr cs) (skyComponent_bound hu i)
  have b := mul_le_of_le_one_right
    (mul_nonneg (sub_nonneg.mpr cs) (abs_nonneg (skyComponent u i))) (skyComponent_bound hu j)
  exact (add_le_add hi' (b.trans a)).trans (by linarith)

def tensorEntry (n : ℕ) (u : Spatial) (sign : ℝ) (i j : TensorIndex) : ℝ :=
  boostEntry n u sign i.1 j.1 * boostEntry n u sign i.2.1 j.2.1 *
    boostEntry n u sign i.2.2 j.2.2

theorem tensorEntry_bound {n : ℕ} (hn : 0 < n) {u : Spatial} (hu : ‖u‖ = 1)
    {sign : ℝ} (hs : |sign| = 1) (i j : TensorIndex) :
    |tensorEntry n u sign i j| ≤ (n:ℝ)^3 := by
  rw [tensorEntry,abs_mul,abs_mul,pow_succ,sq]
  exact mul_le_mul (mul_le_mul (boostEntry_bound hn hu hs _ _) (boostEntry_bound hn hu hs _ _)
    (abs_nonneg _) (by positivity)) (boostEntry_bound hn hu hs _ _) (abs_nonneg _) (by positivity)

def energySet (b : ℝ) := {p : ℝ × Spatial | p.1 ≤ b}

variable (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- F is the vacuum vector created by the given tensor component up to
energy b. Only its spectral mass on a time half-space and on its Lorentz
translates is used. Covariance is stated in norm after the unitary boost. -/
structure TensorVacuum where
  μ : TensorIndex → Measure (ℝ × Spatial)
  F : TensorIndex → ℝ → H
  energy : ∀ i b, 0 < b → μ i (energySet b) = ENNReal.ofReal (‖F i b‖^2)
  boost : ∀ (n : ℕ), 0 < n → ∀ u : Spatial, ‖u‖ = 1 →
    ∃ sign : ℝ, |sign| = 1 ∧ ∀ (i : TensorIndex) (b : ℝ), 0 < b →
      μ i (aimedCap n u b) = ENNReal.ofReal
        (‖∑ j, (tensorEntry n u sign i j : ℂ) • F j b‖^2)

variable {H} (T : TensorVacuum H)

def TensorVacuum.growth (C r : ℝ) : Prop :=
  ∀ b, 0 < b → b ≤ r → ∀ i, ‖T.F i b‖ ≤ C*b^5

theorem TensorVacuum.squared {C r : ℝ} (h : T.growth C r) :
    BoostGrowth T.μ 10 6 ((Fintype.card TensorIndex:ℝ)^2*C^2) r := by
  refine boostGrowth_of_rows (V := fun _ => H) (fun _ => T.F) ?_ (sq_nonneg _) ?_
  · intro l i b hb hr
    refine (pow_le_pow_left₀ (norm_nonneg _) (h _ hb hr i) 2).trans_eq ?_
    ring
  intro i n hn u hu
  obtain ⟨s,hs,e⟩ := T.boost n hn u hu
  refine ⟨fun j => ↑(tensorEntry n u s i j),?_,fun b hb _ => e i b hb⟩
  intro j
  rw [Complex.norm_real,Real.norm_eq_abs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (tensorEntry_bound hn hu hs i j) 2).trans_eq (by ring)

#print axioms XuGap.skyComponent_bound
#print axioms XuGap.boostEntry_bound
#print axioms XuGap.tensorEntry_bound
#print axioms XuGap.TensorVacuum.squared
end XuGap
