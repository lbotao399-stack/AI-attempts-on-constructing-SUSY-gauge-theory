import TargetContactJets.Expansion

/-! One list name per base list, no copy in a higher budget. A singleton has exactly one coordinate. -/

namespace TargetContactJets
noncomputable section
open MeasureTheory Filter Topology
open scoped ContDiff
open TargetGradedClusters TargetPlaneJets
variable {ι : Type*} {d : ι → ℕ} {m : ℕ}
abbrev Coord (d : ι → ℕ) := Σ i, Σ k, Fin k → Fin (4*d i)

abbrev Data (d : ι → ℕ) := Coord d → ℂ

abbrev Functions (d : ι → ℕ) := (i : ι) → Chart (4*d i) → ℂ

def read (W : Functions d) (j : Coord d) : ℂ :=
  iteratedFDeriv ℝ j.2.1 (W j.1) 0 (fun i => unitAxis (j.2.2 i)) / (j.2.1.factorial:ℂ)

def block (u : Data d) (i : ι) (k : ℕ) (p : Chart (4*d i)) : ℂ :=
  ∑ a : Fin k → Fin (4*d i), productAt p a * u ⟨i,k,a⟩

def cut (u : Data d) (i : ι) (h : ℤ) (p : Chart (4*d i)) : ℂ :=
  through h fun k => block u i k p

theorem read_block (W : Functions d) (i : ι) (k : ℕ) (p : Chart (4*d i)) :
    block (read W) i k p =
      iteratedFDeriv ℝ k (W i) 0 (fun _ => p) / (k.factorial:ℂ) := by
  rw [expand,Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => (mul_div_assoc _ _ _).symm

theorem read_cut (W : Functions d) (i : ι) (h : ℤ) (p : Chart (4*d i)) :
    cut (read W) i h p = jet h (W i) p := by
  unfold cut jet
  simp only [read_block]

theorem singleton_value (W : Functions d) (j : Coord d) (h : d j.1 = 0) :
    read W j = W j.1 0 := by
  rcases j with ⟨i,k,a⟩
  change d i = 0 at h
  cases k with
  | zero => simp [read,iteratedFDeriv_zero_apply]
  | succ k =>
    have w := (a 0).isLt
    omega

end
end TargetContactJets

#print axioms TargetContactJets.Coord
#print axioms TargetContactJets.Data
#print axioms TargetContactJets.Functions
#print axioms TargetContactJets.read
#print axioms TargetContactJets.block
#print axioms TargetContactJets.cut
#print axioms TargetContactJets.read_block
#print axioms TargetContactJets.read_cut
#print axioms TargetContactJets.singleton_value
