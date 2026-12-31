import ChargeLimit.LowerTransport

/-! Entrywise agreement on the lower words determines the compact
insertion on the whole carrier and hence the norm-limit point row. -/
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

def Agrees (j : D₀ → D) (A : Sharp (wordNorm G₀) S₀) (B : Sharp (wordNorm G) S) : Prop :=
  ∀ e, Scale e → ∀ f : Profile, HasCompactSupport (⇑f) → ∀ x y,
    A.value e f x y = B.value e f (j x) (j y)

variable {A : Sharp (wordNorm G₀) S₀} {B : Sharp (wordNorm G) S}
    {e : ℝ} {f : Profile}

theorem agree_iff : Agrees j A B ↔
    ∀ e, Scale e → ∀ f : Profile, HasCompactSupport (⇑f) → ∀ v,
      h.unitary C₀ C (V.model.read A e f v) = W.model.read B e f (h.unitary C₀ C v) := by
  constructor
  · intro ha e he f hf v
    refine C₀.words.total.induction_on
      (p:=fun u => h.unitary C₀ C (V.model.read A e f u) =
        W.model.read B e f (h.unitary C₀ C u)) v
      (isClosed_eq (by fun_prop) (by fun_prop)) ?_
    intro y
    refine (h.dense C).eq_of_inner_right ℂ fun x => ?_
    change ⟪C.eval (j x),h.unitary C₀ C (V.model.read A e f (C₀.eval y))⟫_ℂ =
      ⟪C.eval (j x),W.model.read B e f (h.unitary C₀ C (C₀.eval y))⟫_ℂ
    rw [h.unitary_eval y,← h.unitary_eval (C₀:=C₀) x,(h.unitary C₀ C).inner_map_map,
      h.unitary_eval x]
    exact (V.model.read_entry A he hf x y).trans
      ((ha _ he _ hf x y).trans (W.model.read_entry B he hf (j x) (j y)).symm)
  intro hu e he f hf x y
  refine (V.model.read_entry A he hf x y).symm.trans ?_
  change ⟪C₀.eval x,V.model.read A e f (C₀.eval y)⟫_ℂ = _
  rw [← (h.unitary C₀ C).inner_map_map,hu e he f hf,h.unitary_eval,h.unitary_eval]
  exact W.model.read_entry B he hf (j x) (j y)

theorem point (ha : Agrees j A B) (he : Scale e) (v : C₀.H) :
    h.unitary C₀ C ((V.model.smeared A).point e v) =
      (W.model.smeared B).point e (h.unitary C₀ C v) := by
  have ht := ((ContinuousLinearMap.apply ℂ C₀.H v).continuous.tendsto _).comp
    ((V.model.smeared A).limit he)
  have hs := ((ContinuousLinearMap.apply ℂ C.H (h.unitary C₀ C v)).continuous.tendsto _).comp
    ((W.model.smeared B).limit he)
  refine tendsto_nhds_unique_of_eventuallyEq (((h.unitary C₀ C).continuous.tendsto _).comp ht) hs ?_
  filter_upwards [eventually_mem_nhdsWithin] with r hr
  exact (h.agree_iff V W).mp ha e he _ (mollifier_compact hr) v

end Generation
end ChargeLimit.Heat
