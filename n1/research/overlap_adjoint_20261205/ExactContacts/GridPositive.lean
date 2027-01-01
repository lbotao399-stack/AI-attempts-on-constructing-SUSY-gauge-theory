import ExactContacts.GridComparison
import ExactContacts.SimultaneousTests

/-!
# One finite-table relative error bound including zero profiles
-/

noncomputable section
namespace ExactContacts.Sampling

open MeasureTheory Filter Topology XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure LatticeGap LatticeGap.Xi ExactContacts.Marked MagneticVacuum
variable {P : Programme} {X : Xi.Auxiliary P} {i N d : ℕ} {f g F G : GoT.Test} {q ε : ℝ}
open scoped ComplexOrder

theorem zero_pair (s : SepP X.d [f,g]) (a : 2*X.d ≤ P.tr.side i)
    (v : f = 0 ∨ g = 0) (N d : ℕ) :
    finitePair X i N f g d = 0 ∧ X.pair i N f g = 0 := by
  rw [(exact_pair s a (Nat.lt_succ_self (slotCount (X.size N)))).2]
  rcases v with rfl|rfl <;> simp [finitePair,finiteNumerator,readout]

theorem positive_grid (p : 0 < q) (j : q ≤ 1/2) :
    ∃ K : ℕ, 0 < K ∧ ∀ {P : Programme} {X : Xi.Auxiliary P} {f g : GoT.Test},
    ExactContacts.Marked.Profiles X.d f g →
    ∀ᶠ N in atTop, ∀ i, 2*X.d ≤ P.tr.side i → P.tr.β i N ≤ (X.size N:ℝ)^2 →
    ∀ l d : ℕ, K*((X.size N)^4+l) ≤ d →
      ‖finitePair X i N f g d - X.pair i N f g‖ ≤
        4*q^((X.size N)^4+l)*‖X.pair i N f g‖ := by
  obtain ⟨K,k,h⟩ := normalized_grid p j
  refine ⟨K,k,?_⟩
  intro P X f g t
  by_cases z : f = 0 ∨ g = 0
  · refine .of_forall fun N i a _ l d _ => ?_
    obtain ⟨u,v⟩ := zero_pair t.sep a z N d
    simp [u,v]
  push_neg at z
  filter_upwards [h t.sep t z.1 z.2 (fun x => (norm_re (t.left x)).le)
    (fun y => (norm_re (t.right y)).le)] with N r
  exact fun i a b l d w => (r i a b l d w).2

def sufficient (X : Xi.Auxiliary P) (K : ℕ) (d : ℕ → ℕ → ℕ) : Prop :=
  ∀ᶠ i in atTop, ∀ᶠ N in atTop, K*(X.size N)^4 ≤ d i N

theorem positive_cutoff :
    ∃ K : ℕ, 0 < K ∧ ∀ {P : Programme} (X : Xi.Auxiliary P) (d : ℕ → ℕ → ℕ),
      sufficient X K d →
      ∀ᶠ i in atTop, ∀ᶠ N in atTop,
        0 < finiteVacuum (X.size N) (d i N) (P.tr.β i N) := by
  obtain ⟨K,h,t⟩ := physical_grid (q:=1/2) (by norm_num) (by norm_num)
  refine ⟨K,h,?_⟩
  intro P X d b
  have f : X.f ≠ 0 := by intro e; simpa [e] using X.f_int
  have g : X.g ≠ 0 := by intro e; simpa [e] using X.g_int
  filter_upwards [P.tr.side_lim.eventually_ge_atTop (2*X.d),b] with i a v
  filter_upwards [running_ceiling X i,t X.sep (original_profiles X) f g,v] with N c j y
  have m := (abs_le.mp (j i a c 0 (d i N) y).1).1
  have z := original_pos X i N
  have s := mul_lt_of_lt_one_left z (pow_lt_one₀ (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num) (pow_ne_zero 4 (NeZero.ne (X.size N))))
  rw [Nat.add_zero] at m
  linarith only [m,s]

end ExactContacts.Sampling
