import ChargeLimit.ShellUniform

/-! At every fixed time-ordered probe the only scalar growth inputs
are the measured moments up to order k+2 and the three external costs. -/
noncomputable section
open Paper Filter Set
open scoped Topology SchwartzMap
namespace ChargeLimit.Separated
open Ordered
variable {N : ℕ+} {a R δ : ℝ} {k n : ℕ}

variable {P : Regulators} {l : Fin k → Paper.Field} {u v : ℕ → ℂ} {e : Option Bool}
  {g : 𝓢(Points (k+1),ℂ)} {K : Set (Points (k+1))} {α : Fin 4} {r : Fin (k+1)}

theorem zero (h : P.Scaling) (hp : Allowed P e) (hs : Slow P (price P u v l α))
    (r : Fin (k+1)) (hg : TimeOrdered g) :
    Tendsto (series P h.cutoff u v e α r l g) atTop (𝓝 0) := by
  have hb : Bornology.IsVonNBounded ℂ ({g} : Set 𝓢(Points (k+1),ℂ)) :=
    Bornology.isVonNBounded_singleton _
  exact (uniform h hp hs r hg.1 hg.2 hb (by simp)).tendsto_at (Set.mem_singleton g)

theorem vanish (h : P.Scaling) (hm : Moments P k) (hl : Letters P l)
    (hu : Slow P (fun n => ‖u n‖)) (hv : Slow P (fun n => ‖v n‖))
    (hp : Allowed P e) (α : Fin 4) (r : Fin (k+1)) (hg : TimeOrdered g) :
    Tendsto (series P h.cutoff u v e α r l g) atTop (𝓝 0) :=
  zero h hp (paid h hm hl hu hv α) r hg

lemma ordinary (P : Regulators) : Allowed P none :=
  Eventually.of_forall fun _ => trivial

lemma projected (hw : ∀ᶠ n in atTop, Finite.IndexWindow (P.N n) P.c)
    (b : Bool) : Allowed P (some b) := hw

end ChargeLimit.Separated
