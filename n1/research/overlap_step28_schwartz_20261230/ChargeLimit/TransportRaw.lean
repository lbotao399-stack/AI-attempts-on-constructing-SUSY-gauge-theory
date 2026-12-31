import ChargeLimit.TransportCurrent

/-! Conditional transfer of the two bare tree estimates to a finite quantitative statement about the fitted ratio and current. -/
noncomputable section
open Filter
open scoped Topology BigOperators
namespace ChargeLimit.Transport
open Channel
variable {C L H : ℝ}
variable {E : ℕ → Type} [∀ s, NormedAddCommGroup (E s)] [∀ s, NormedSpace ℂ (E s)]
variable {s i n N : ℕ}
variable {T : Tower E} {p : Prices}

structure Raw (T : Tower E) (p : Prices) {N : ℕ} (x y : E (N+1)) (ε : ℝ) : Prop where
  first : Priced T p x
  second : Priced T p y
  fermion : ‖T.read (N+1) x - Channel.fermion‖ ≤ ε
  gauge : ‖T.read (N+1) y - Channel.gauge‖ ≤ ε

def gap (u v : Read) :=
  ‖quotient u v - 1‖ + ‖primary (mix u v) - 1‖ + ‖secondary (mix u v)‖

theorem Close.gap_le {u v : Read} {d : ℝ} (h : Close u v d) : gap u v ≤ 13*d := by
  unfold gap
  linarith [h.ratio_error,h.primary_bound,h.secondary_bound]

variable {x y : E (N+1)} {ε : ℝ}

theorem Raw.close (h : Raw T p x y ε) (e : Estimates T p (N+1))
    (hs : allowance (p.L N) + ε ≤ 1/10) :
    Close (T.w (N+1) x) (T.w (N+1) y) (allowance (p.L N) + ε) :=
  ⟨(norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (e.leakage h.first) h.fermion),
   (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans
    (add_le_add (e.leakage h.second) h.gauge),hs⟩

theorem Raw.current (h : Raw T p x y ε) (e : Estimates T p (N+1))
    (hs : allowance (p.L N) + ε ≤ 1/10) :
    gap (T.w (N+1) x) (T.w (N+1) y) ≤ p.L N ^ (-(9/10:ℝ)) + 13 * ε := by
  apply (h.close e hs).gap_le.trans
  have hl := (e.step N (Nat.lt_succ_self N)).ratio.lpos
  have hr : 0 < p.L N ^ (-(9/10:ℝ)) := by positivity
  unfold allowance
  linarith

end ChargeLimit.Transport
