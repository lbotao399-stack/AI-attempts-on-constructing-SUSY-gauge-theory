import ChargeLimit.ScoreWork
import ChargeLimit.ScoreRow

/-! An explicit nonflat tree input at every nontrivial period. The signed coefficient is distinguishable on a minimizing lift. -/
noncomputable section
open Paper Matrix Filter
open scoped Matrix.Norms.L2Operator Topology
namespace ChargeLimit.Tree
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {a b : Fin 3}

open Whitney (Sites Edges Faces curl down diff)
variable {U V : ℝ → GaugeField N} {A B : Links N} {u : ℝ → GaugeField (N*2)} {D : Links (N*2)}

open Equation (Edge spot)
variable {p : Force.Face N} {e : Edge N} {r : Bool}

variable {c : SU2 → ℝ} (K : Force.Collar c) {β : ℝ}

def stripe (N : ℕ+) : Edges N :=
  fun i x => if i = 0 ∧ x 1 = 0 then 1 else 0

lemma stripe_transverse (N : ℕ+) : Transverse (stripe N) := by
  intro i x
  by_cases h : i = 0
  · subst i
    simp [stripe,unitStep]
  simp [stripe,h]

lemma stripe_active (hn : 1 < N.val) : curl (stripe N) ≠ 0 := by
  haveI : Fact (1 < N.val) := ⟨hn⟩
  intro h
  have he := congrArg (fun F : Faces N => F 1 0 0) h
  simp [Whitney.delta,stripe,unitStep] at he

def stripeField (N : ℕ+) : Links N :=
  fun b => if b = 0 then stripe N else 0

theorem nonvanishing (hn : 1 < N.val) (hz : 0 < factor K β) :
    ∃ x : Sites N, ∀ α, gaugeRead K β (stripeField N) x α ≠ 0 := by
  obtain ⟨i,x,hi⟩ := work_ne (stripe_transverse N) (stripe_active hn)
  refine ⟨x,fun α => Adapter.detected x α _ (i:=i) (a:=0) ?_⟩
  simpa [stripeField] using mul_ne_zero hz.ne' hi

theorem tree_sign (hn : 1 < N.val) (hb : β ≠ 0) (hz : 0 < factor K β) :
    ∃ u : ℝ → GaugeField (N*2), Feasible (lift (stripeField N)) u ∧
      HasRate β c u (factor K β * (effective (stripeField N) / 4)) ∧
      ∃ i x, ∃ Y : ℝ, Y ≠ 0 ∧
        HasDerivAt (fun t => Adapter.ward β (wilsonFamily N β K.valid) x i 0 (u t)) Y 0 ∧
        HasDerivAt (fun t => Adapter.literal β (wilsonFamily N β K.valid) x i 0 (u t)) (2*Y) 0 ∧
        ¬HasDerivAt (fun t => Adapter.literal β (wilsonFamily N β K.valid) x i 0 (u t)) (-2*Y) 0 := by
  obtain ⟨u,D,hf,h,hd,_⟩ := realizing (lifted (stripeField N))
  obtain ⟨i,x,hi⟩ := work_ne (stripe_transverse N) (stripe_active hn)
  have hl := h.literal K hd hb x i 0
  refine ⟨u,hf,(h.weighted_optimal K (lifted _) hf.2 hb hz).mpr hd,i,x,_,?_,
    h.ward K hd hb x i 0,hl,fun q => ?_⟩
  · simp [stripeField,hz.ne',hi]
  have hh := hl.unique q
  have hn' : factor K β * symmetricForce (stripeField N 0) i x ≠ 0 := by
    simp [stripeField,hz.ne',hi]
  exact hn' (by linarith)

end ChargeLimit.Tree
