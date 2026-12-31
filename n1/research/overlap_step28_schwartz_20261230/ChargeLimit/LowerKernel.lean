import ChargeLimit.LowerInsertion

/-! A lower-family comparison on scalar compact insertions and a
generating Gram map determine all interior ordered correlations. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D E : Type} [AddCommGroup D] [Module ℂ D]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t : ℝ}
variable {D₀ : Type} [AddCommGroup D₀] [Module ℂ D₀]
    {G₀ : Entries D₀} {S₀ : ℝ → Three → D₀ → D₀} {j : D₀ → D}
variable {C₀ : Carrier G₀} {C : Carrier G}
namespace Generation
variable (h : Generation G₀ G j) (k : Compatible G S₀ S j)
    (V : Evolution C₀ S₀) (W : Evolution C S)

open Ordered Tubes
variable {A : Insertions (wordNorm G₀) S₀} {B : Insertions (wordNorm G) S}
    (ha : ∀ l, Agrees j (A l) (B l))
include h k ha

theorem chain {n : ℕ} (l : Fin (n+1) → Paper.Field) {e : ℝ} {z : ComplexPoints (n+1)}
    (hz : Fits e z) (v : C₀.H) :
    h.unitary C₀ C ((V.model.rows A).chain e l z v) =
      (W.model.rows B).chain e l z (h.unitary C₀ C v) := by
  induction n with
  | zero => exact h.point V W (ha (l 0)) hz.1 v
  | succ n ih =>
    let u := gap e (z 0) (z (Fin.succ 0))
    let m := fun i : Fin (n+1) => l i.succ
    let y := fun i : Fin (n+1) => z i.succ
    change h.unitary C₀ C ((V.model.smeared (A (l 0))).point e
      (V.flow.act u ((V.model.rows A).chain e m y v))) =
      (W.model.smeared (B (l 0))).point e
        (W.flow.act u ((W.model.rows B).chain e m y (h.unitary C₀ C v)))
    rw [h.point V W (ha (l 0)) hz.1,h.intertwine k V W hz.first,ih m hz.tail]

theorem kernel {o : D₀} {p : D} (ho : VacuumPair G₀ S₀ o) (ho' : VacuumPair G S p)
    (hp : wordNorm G (j o - p) = 0)
    {n : ℕ} (l : Fin n → Paper.Field) (z : ComplexPoints n) :
    (V.model.rows A).kernel (V.endpoint ho).ends l z =
      (W.model.rows B).kernel (W.endpoint ho').ends l z := by
  have hu : h.unitary C₀ C (V.endpoint ho).vec = (W.endpoint ho').vec := by
    change h.unitary C₀ C (C₀.eval o) = C.eval p
    rw [h.unitary_eval,← sub_eq_zero,← norm_eq_zero,← map_sub,C.length]
    exact hp
  cases n with
  | zero => rfl
  | succ n =>
    by_cases hz : ∃ e, Fits e z
    · obtain ⟨e,he⟩ := hz
      rw [Rows.evaluate _ _ _ he,Rows.evaluate _ _ _ he]
      change ⟪(V.endpoint ho).vec,(V.model.rows A).chain e l z (V.endpoint ho).vec⟫_ℂ =
        ⟪(W.endpoint ho').vec,(W.model.rows B).chain e l z (W.endpoint ho').vec⟫_ℂ
      rw [← (h.unitary C₀ C).inner_map_map,h.chain k V W ha l he,hu]
    simp only [Rows.kernel,Rows.nonempty,dif_neg hz]

end Generation
end ChargeLimit.Heat
