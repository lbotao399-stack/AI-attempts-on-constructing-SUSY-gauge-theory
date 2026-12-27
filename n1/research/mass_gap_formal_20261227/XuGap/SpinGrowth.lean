import XuGap.CovariantRows
import XuGap.SpinCube
import XuGap.FullVacuumMean

/-!
# Cubic spinor columns

Use a unit axis or its negative. The Lorentz boost of a chiral
component acts on all three spin slots. The other chirality uses
the conjugate. All constants below are uniform in the sector.
-/
noncomputable section
open Real MeasureTheory
open scoped ENNReal ComplexConjugate
namespace XuGap

def spinRow (star : Bool) (n : ℕ) (u : Spatial) (i j : SpinTriple) : ℂ :=
  let a := spinCubeEntry n (fun k => u k) i j
  if star then conj a else a

theorem spinRow_bound (star : Bool) {n : ℕ} (hn : 0 < n)
    {u : Spatial} (hu : ‖u‖ = 1) (i j : SpinTriple) :
    ‖spinRow star n u i j‖^2 ≤ (n:ℝ)^3 := by
  have h := spinCubeEntry_bound hn (u := fun k => u k)
    (by rw [← spatial_sq,hu,one_pow]) i j
  cases star
  · exact h.1
  exact h.2

variable {Λ : Type*} {V : Λ → Type*}
    [∀ l, NormedAddCommGroup (V l)] [∀ l, InnerProductSpace ℂ (V l)]
    {μ : Λ → Measure (ℝ × Spatial)} {C K r : ℝ}

/-- The unitary implementing a boost disappears after taking the norm.
The choice of the index i and of the field is made before the boost. -/
structure SpinVacuum (μ : Λ → Measure (ℝ × Spatial)) (C r : ℝ)
    (F : ∀ l, SpinTriple → ℝ → V l) (i : SpinTriple) (star : Bool) : Prop where
  nonneg : 0 ≤ C
  radius : 0 < r
  bound : ∀ l j b, 0 < b → b ≤ r → ‖F l j b‖^2 ≤ C*b^9
  covariant : ∀ l (n : ℕ), 0 < n → ∀ u : Spatial, ‖u‖ = 1 →
    ∃ v : Spatial, (v = u ∨ v = -u) ∧ ∀ b, 0 < b → b ≤ r →
      μ l (aimedCap n u b) =
        ENNReal.ofReal (‖∑ j, spinRow star n v i j • F l j b‖^2)

variable {F : ∀ l, SpinTriple → ℝ → V l} {i : SpinTriple} {star : Bool}

theorem SpinVacuum.growth (S : SpinVacuum μ C r F i star) :
    BoostGrowth μ 9 3 ((Fintype.card SpinTriple:ℝ)^2*C) r := by
  refine boostGrowth_of_rows F S.bound S.nonneg ?_
  intro l n hn u hu
  obtain ⟨v,hv,e⟩ := S.covariant l n hn u hu
  have hv' : ‖v‖ = 1 := by rcases hv with h|h <;> simp [h,hu]
  exact ⟨spinRow star n v i,spinRow_bound star hn hv' i,e⟩

theorem SpinVacuum.mean (S : SpinVacuum μ C r F i star)
    (hk : 0 < K)
    (read : ∀ l j, ‖F l i (K*trialEnergy j)‖^2 =
      (μ l).real (futureCap (K*trialEnergy j)))
    (inner : ∀ n : ℕ, 0 < n → MeanSmall (fun l j =>
      (μ l).real (futureCap (K*trialEnergy j) ∩ massSlice (K*trialEnergy j) n) /
        (K*trialEnergy j)^9)) :
    MeanSmall (fun l j => ‖F l i (K*trialEnergy j)‖ /
      (trialEnergy j^4 * √(trialEnergy j))) :=
  curl_column_mean hk (S.growth.full_mean (d := 3) rfl (by decide)
    (mul_nonneg (sq_nonneg _) S.nonneg) S.radius hk inner)
    _ (fun _ _ => norm_nonneg _) read

#print axioms XuGap.spinRow_bound
#print axioms XuGap.SpinVacuum.growth
#print axioms XuGap.SpinVacuum.mean
end XuGap
