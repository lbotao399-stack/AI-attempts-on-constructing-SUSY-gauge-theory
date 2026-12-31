import LatticeGap.Limit

/-! Elementary cutoff growth measured in inverse powers of the actual lattice spacing. A fixed constant can always be absorbed in one extra power. -/
noncomputable section
namespace BoundaryWords
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology LatticeGap
variable {tr : Trajectory} {f g : ℕ → ℝ} {i N k l : ℕ}

def scale (tr : Trajectory) (N : ℕ) : ℝ := (tr.a N)⁻¹

theorem scale_pos (tr : Trajectory) (N : ℕ) : 0 < scale tr N := inv_pos.mpr (tr.a_pos N)

theorem scale_large (tr : Trajectory) : Tendsto (scale tr) atTop atTop :=
  (tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr
    ⟨tr.a_lim,Eventually.of_forall tr.a_pos⟩))

theorem scale_ge (tr : Trajectory) (r : ℝ) : ∀ᶠ N in atTop, r ≤ scale tr N :=
  (scale_large tr).eventually (eventually_ge_atTop r)

def Grows (tr : Trajectory) (f : ℕ → ℝ) : Prop :=
  ∃ k : ℕ, ∀ᶠ N in atTop, |f N| ≤ (scale tr N)^k

theorem growth_const (tr : Trajectory) (c : ℝ) : Grows tr (fun _ => c) :=
  ⟨1,by simpa only [pow_one] using scale_ge tr |c|⟩

theorem Grows.mono (h : Grows tr g) (q : ∀ᶠ N in atTop, 0 ≤ f N ∧ f N ≤ g N) :
    Grows tr f := by
  obtain ⟨k,u⟩ := h
  refine ⟨k,?_⟩
  filter_upwards [q,u] with N e a
  exact (abs_of_nonneg e.1).le.trans (e.2.trans ((le_abs_self _).trans a))

theorem Grows.mul (a : Grows tr f) (b : Grows tr g) : Grows tr (fun N => f N * g N) := by
  obtain ⟨k,h⟩ := a
  obtain ⟨l,s⟩ := b
  refine ⟨k+l,?_⟩
  filter_upwards [h,s] with N hN sN
  rw [abs_mul,pow_add]
  exact mul_le_mul hN sN (abs_nonneg _) ((abs_nonneg _).trans hN)

theorem Grows.pow (a : Grows tr f) (k : ℕ) : Grows tr (fun N => (f N)^k) := by
  induction k with
  | zero => simpa only [pow_zero] using growth_const tr 1
  | succ k ih => simpa only [pow_succ] using ih.mul a

#print axioms BoundaryWords.scale
#print axioms BoundaryWords.scale_pos
#print axioms BoundaryWords.scale_large
#print axioms BoundaryWords.scale_ge
#print axioms BoundaryWords.Grows
#print axioms BoundaryWords.growth_const
#print axioms BoundaryWords.Grows.mono
#print axioms BoundaryWords.Grows.mul
#print axioms BoundaryWords.Grows.pow

end BoundaryWords
end
