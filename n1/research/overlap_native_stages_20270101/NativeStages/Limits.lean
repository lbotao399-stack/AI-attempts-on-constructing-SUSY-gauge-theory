import NativeStages.Readings

/-! Unchanged functionals and unchanged subsequences, for a general field assignment and with no new compactness hypothesis. -/

noncomputable section

open Filter Topology Set Function
open scoped BigOperators ComplexConjugate Matrix
open GoT LatticeGap
open LatticeDag LatticeDag.BoundsSplit LatticeDag.Ordered LatticeDag.OneMap
open WeightTurn (window window_fixes window_dim)
open NativeDelay (truncate Rising window_small window_cap window_refl window_parity)
open NativeWindow LatticeDag.FieldNodes LatticeDag.Construct LatticeDag.Split LatticeOpen
open LatticeDag.NameList LatticeGap.Xi
namespace NativeStages

variable {tr : Trajectory} {i N n d k : ℕ} {m : ℕ → ℕ} {v : Label}
variable {R R' : Renormalization tr} {D : Notes tr}
variable {A : Finset Label} {w : BoundsSplit.Word} {δ ε M : ℝ}
variable {P : Programme} {X : LatticeGap.Xi.Auxiliary P}
  {o : Ordered.Fields P} {B : Notes P.tr}
variable {op : Selection P.R → Moves} {names : Names}
open LatticeDag.Xi
variable {p : Tendsto m atTop atTop} {s : Selection (program P m p).R}
    {q e : ℕ → ℕ} {ω : LatticeGap.Xi.Word ((program P m p).limit s).T.L → ℂ}

theorem limitA (u : StrictMono q) (h : IsLimitA (P := program P m p) s q e ω) :
    IsLimitA (P := P) (old P p s) q e ω :=
  fun l a => (on_A (P := P) (p := p) s u e l).limit (h l a)

theorem limitP (u : StrictMono q) (h : IsLimitP (auxiliary X p) s q e ω) :
    IsLimitP X (old P p s) q e ω :=
  fun l a => (on_P X (p := p) s u e l).limit (h l a)

theorem limitZero (u : StrictMono q) (h : IsLimit0 (auxiliary X p) s q e ω) :
    IsLimit0 X (old P p s) q e ω := by
  intro l a
  exact ((on_zero X (p := p) s u e l).sub (ω _)).tiny (h l a)

theorem convergence (u : StrictMono q) (h : Converges (auxiliary X p) s q e) :
    Converges X (old P p s) q e where
  wordsA l a := by
    obtain ⟨c,v⟩ := h.wordsA l a
    exact ⟨c,(on_A (P := P) (p := p) s u e l).limit v⟩
  words l a := by
    obtain ⟨c,v⟩ := h.words l a
    exact ⟨c,(on_P X (p := p) s u e l).limit v⟩

end NativeStages

#print axioms NativeStages.limitA
#print axioms NativeStages.limitP
#print axioms NativeStages.limitZero
#print axioms NativeStages.convergence
