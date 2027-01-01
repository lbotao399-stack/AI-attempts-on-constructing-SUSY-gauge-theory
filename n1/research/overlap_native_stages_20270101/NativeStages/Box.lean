import NativeStages.Reindex

/-! Carry the box-flux premise back to the unprojected programme, with its original constants and currents. -/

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
open Energy

theorem box (p : Tendsto m atTop atTop) (h : BoxFlux (program P m p) names) :
    BoxFlux P names := by
  obtain ⟨κ,C,b,t⟩ := h
  refine ⟨κ,C,b,?_⟩
  intro μ α α' g f k u ε e
  have a : ∀ᶠ i in atTop, ∀ ν, window (m i) (names.Jb ν α') = names.Jb ν α' :=
    eventually_all.mpr fun ν => stay p _
  filter_upwards [t μ α α' g f k u ε e,a,stay p (names.J μ α)] with i h x y
  intro r z v c d
  filter_upwards [h r z v c d] with N s
  have q (ν : Fin 4) := fixed_two P.R (x ν) y N (partialT ν g) f
  change ‖∑ ν, (truncate P.R m).corr i N ![names.Jb ν α',names.J μ α]
    ![partialT ν g,f] - _‖ ≤ ε at s
  simp only [q] at s
  exact s

theorem word_rotate (p : Tendsto m atTop atTop)
    (h : Energy.Choice P.tr → BoxFlux P names → WordRotationO P o.R (opsOf op)) :
    Energy.Choice (program P m p).tr → BoxFlux (program P m p) names →
    WordRotationO (program P m p) (fields o p).R (opsOf (moves (P := P) p op)) :=
  fun u a => rotate (P := P) (R := o.R) (op := op) p (h u (box p a))

end NativeStages

#print axioms NativeStages.box
#print axioms NativeStages.word_rotate
