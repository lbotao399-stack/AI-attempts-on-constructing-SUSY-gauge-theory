import NativeWindow.Zero

/-! The projection acts directly on the jet coefficients, without a preliminary grid or an extra limit. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT LatticeGap
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.OneMap
open WeightTurn (window window_fixes window_dim)
open NativeDelay (truncate Rising window_small window_cap window_refl window_parity)
namespace NativeWindow

variable {tr : Trajectory} {i N n d k : ℕ} {m : ℕ → ℕ} {v : Label}
variable {R R' : Renormalization tr} {D : Notes tr}
variable {A : Finset Label} {w : BoundsSplit.Word} {δ ε M : ℝ}
variable {P : Programme} {X : LatticeGap.Xi.Auxiliary P}
  {o : Ordered.Fields P} {B : Notes P.tr}

open LatticeOpen

theorem respect_average {c} (h : AveragedRenorm X B c) : Respect B := by
  constructor
  · rw [h.generators]
    intro n x u
    rcases u with t|t
    · exact Or.inl (by rw [← window_parity,t])
    · exact Or.inr (by rw [← window_parity,t,map_neg])
  · intro n μ x
    rw [h.reflection,h.reflection,window_refl]

theorem install_average {c} (r : AveragedRenorm X B c) (h : BoundedTests B o) :
    ∃ m, ∃ a : Rising 6 m, AveragedRenorm (auxiliary X a.2.2) (notes B m)
        (fun i N v => c i N (window (m i) v)) ∧ AtWindow B o a.2.2 := by
  obtain ⟨m,a,v⟩ := (exact_test (respect_average r) 6).mp h
  exact ⟨m,a,averaged a r,v⟩

theorem install_zero_average {c} (r : AveragedRenorm X B c) (z : Massless P B o)
    (h : ZeroTests B o) :
    ∃ m, ∃ a : Rising 6 m, AveragedRenorm (auxiliary X a.2.2) (notes B m)
        (fun i N v => c i N (window (m i) v)) ∧ AtWindow B o a.2.2 ∧
      Massless (program P m a.2.2) (notes B m) (fields o a.2.2) := by
  obtain ⟨m,a,v⟩ := (zero_exact (respect_average r) z 6).mp h
  exact ⟨m,a,averaged a r,v,massless_data a.2.2 z⟩

end NativeWindow

#print axioms NativeWindow.respect_average
#print axioms NativeWindow.install_average
#print axioms NativeWindow.install_zero_average
