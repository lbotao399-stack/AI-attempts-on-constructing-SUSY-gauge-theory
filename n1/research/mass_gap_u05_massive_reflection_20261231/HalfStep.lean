import MassBridge.Differences

/-! An exact two-step identity and smoothness give every fixed power of the spacing at residual mass. -/
noncomputable section
namespace MassBridge
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Function MeasureTheory
open XuGap.ActualFiniteSU2OverlapU01
open LatticeGap hiding Good
open LatticeDag.Ordered LatticeDag.Exchange LatticeDag.Compact
open scoped Matrix Matrix.L2OpNorm ComplexConjugate ComplexOrder
open XuGap.ActualU2GaugeMass XuGap.ActualU1GaugeContinuityU01
open TwistedVacuum PairedWords ThermalWords BoundaryWords
open XuGap.ActualU1BlockShiftU01 XuGap.ActualU1GaugeAdmissionU01
open XuGap.ActualMicroscopicRowsU01 LatticeDag.Periodic
open LatticeDag.BoundsSplit LatticeDag.OneMap
variable {n : ℕ} [NeZero n] {P Q : Config n → Obs n} {U : Config n}
variable {β u m s r t η : ℝ} {a : Fin 4} {d : ℕ}
variable {tr : Trajectory} {i N k l : ℕ} {μ : Fin 4} {δ : ℝ}
variable {D : Notes tr} {W : Fin k → Word} {z : Constants}
open LatticeMove
variable {M : ℕ → ℝ} {K : Label → ℕ} {V : Label} {b j : ℕ}
open GoT
variable {w p q : Word} {A B L : SeriesWord} {j' : ℕ}

theorem residual_parity (p : NumberData D z) (μ : Fin 4) (hd : 0 < δ)
    (h : Inside tr i δ w) : Alternating (floating D i μ (original w)) := by
  intro j
  filter_upwards [moved_boxes μ hd h j,moved_boxes μ hd h (j+2)] with N a b
  let v := PairedWords.delta tr μ N
  let d : Fin 4 → ℤ := fun ν => if μ = ν+1 then -1 else 0
  have f (q : Mark) (hq : q ∈ shiftList (j • v) w) : InBox tr i q.2 := by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hq
    exact a c hc
  have g (q : Mark) (hq : q ∈ shiftList (j • v) w) :
      InBox tr i (shiftT (latticeVec tr N d) q.2) := by
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hq
    change InBox tr i (shiftT (latticeVec tr N d) (shiftT (j • v) c.2))
    rw [show latticeVec tr N d = 2 • v from twice_delta tr μ N,shift_step]
    exact b c hc
  have e := translate_word p i N d _ f g
  rw [show latticeVec tr N d = 2 • v from twice_delta tr μ N,twice_word] at e
  simp only [floating,shifted_original]
  exact e


theorem mass_move (v : Conventions D) (p : NumberData D z)
    (c : Norms D i μ K) (hd : 0 < δ) (h : Inside tr i δ w) (l : ℕ) :
    ∀ᶠ N in atTop, ‖massWord D i N w -
      massWord D i N (shiftList (PairedWords.delta tr μ N) w)‖ ≤ tr.a N ^ l := by
  let t := costOf K (original w)
  obtain ⟨C,_,q⟩ := norm_gains v c (t+l+1) (original w)
  filter_upwards [q,(residual_parity p μ hd h).bound (t+l) 0,scale_ge tr C] with N f a g
  have e := (a.trans (f 0))
  rw [zero_depth,Nat.zero_add,show t+l+1 = t+(l+1) by omega] at e
  have d := e.trans (absorb_power tr t l N g)
  rw [norm_sub_rev]
  have u : shiftList 0 w = w := by
    have j : shiftM 0 = id := by
      funext p
      refine Prod.ext ?_ ?_
      · rfl
      ext x
      change p.2 (x - 0) = p.2 x
      rw [sub_zero]
    rw [shiftList,j,List.map_id]
  simpa only [firstDiff,floating,shifted_original,Nat.zero_add,zero_smul,one_smul,u] using d

#print axioms MassBridge.residual_parity
#print axioms MassBridge.mass_move

end MassBridge
end
