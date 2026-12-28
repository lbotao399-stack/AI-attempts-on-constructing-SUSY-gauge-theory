import CapDisplacement
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# One-sided extrapolation without a modulus of continuity at the boundary

Each induction step takes one forward difference, hence uses only
positive arguments for the samples. The value at the boundary is
allowed to be a separately constructed spatial matrix element.
-/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap
namespace EnergyUnits

set_option maxHeartbeats 1850000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 5000

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ B ε : ℝ}

def forward_jet (f : ℕ → ℝ → E) (n : ℕ) (ρ B : ℝ) :=
  (∀ i < n, ∀ x ∈ Icc (0:ℝ) (n * ρ),
    HasDerivWithinAt (f i) (f (i+1) x) (Icc 0 (n * ρ)) x) ∧
  ∀ x ∈ Icc (0:ℝ) (n * ρ), ‖f n x‖ ≤ B

theorem forward_step {n : ℕ} {f : ℕ → ℝ → E}
    (h : forward_jet f (n+1) ρ B) (hp : 0 ≤ ρ) :
    forward_jet (fun i x => f i (ρ+x) - f i x) n ρ (B * ρ) := by
  have e : ((n+1 : ℕ) : ℝ)*ρ = ρ+n*ρ := by push_cast; ring
  have sub : Icc (0:ℝ) (n*ρ) ⊆ Icc 0 (((n+1 : ℕ) : ℝ)*ρ) :=
    Icc_subset_Icc le_rfl (by rw [e]; linarith)
  have shift : MapsTo (fun x => ρ+x) (Icc (0:ℝ) (n*ρ)) (Icc 0 (((n+1 : ℕ) : ℝ)*ρ)) :=
    fun x hx => ⟨add_nonneg hp hx.1,by rw [e]; exact add_le_add le_rfl hx.2⟩
  constructor
  · intro i hi x hx
    have k := (h.1 i (Nat.lt_succ_of_lt hi) _ (shift hx)).scomp x
      ((hasDerivAt_id' x).const_add ρ).hasDerivWithinAt shift
    rw [one_smul] at k
    exact k.sub ((h.1 i (Nat.lt_succ_of_lt hi) _ (sub hx)).mono sub)
  intro x hx
  have incl : Icc x (ρ+x) ⊆ Icc (0:ℝ) (((n+1 : ℕ) : ℝ)*ρ) :=
    Icc_subset_Icc hx.1 (shift hx).2
  have k := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun u hu => (h.1 n (Nat.lt_succ_self _) u (incl hu)).mono incl)
    (fun u hu => h.2 u (incl (Ico_subset_Icc_self hu)))
    (ρ+x) (right_mem_Icc.mpr (le_add_of_nonneg_left hp))
  rwa [add_sub_cancel_right] at k

theorem forward_bound (n : ℕ) {f : ℕ → ℝ → E}
    (h : forward_jet f n ρ B) (hp : 0 ≤ ρ)
    (a : ∀ i : ℕ, i < n → ‖f 0 (((i+1 : ℕ) : ℝ)*ρ)‖ ≤ ε) :
    ‖f 0 0‖ ≤ B * ρ^n + (2^n-1)*ε := by
  induction n generalizing f B ε with
  | zero =>
    simpa using h.2 0 ⟨le_rfl,by simp⟩
  | succ n ih =>
    have s (i : ℕ) (hi : i < n) :
        ‖f 0 (ρ + ((i+1 : ℕ) : ℝ)*ρ) - f 0 (((i+1 : ℕ) : ℝ)*ρ)‖ ≤ 2*ε := by
      rw [show ρ + ((i+1 : ℕ) : ℝ)*ρ = ((i+1+1 : ℕ) : ℝ)*ρ by push_cast; ring]
      have b := add_le_add (a (i+1) (Nat.succ_lt_succ hi)) (a i (Nat.lt_succ_of_lt hi))
      exact (norm_sub_le _ _).trans (by rwa [two_mul])
    have t := ih (forward_step h hp) s
    have u := a 0 (Nat.zero_lt_succ _)
    simp only [Nat.zero_add,Nat.cast_one,one_mul] at u
    rw [add_zero] at t
    have k := norm_sub_le (f 0 ρ) (f 0 ρ - f 0 0)
    rw [sub_sub_cancel] at k
    exact k.trans ((add_le_add u t).trans_eq (by rw [pow_succ,pow_succ]; ring))

#print axioms XuGap.EnergyUnits.forward_step
#print axioms XuGap.EnergyUnits.forward_bound

end EnergyUnits
end XuGap
