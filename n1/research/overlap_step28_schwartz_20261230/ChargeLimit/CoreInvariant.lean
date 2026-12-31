import ChargeLimit.CoreSmooth
import ChargeLimit.CoreRelative

/-! The smooth time domain is invariant under every
charge polynomial. It is exactly the intersection of their
closed domains. -/
noncomputable section
open Paper Filter MeasureTheory Set
open scoped Topology InnerProductSpace SchwartzMap
namespace ChargeLimit.Heat
variable {D : Type} [AddCommGroup D] [Module ℂ D]
variable {G : Entries D} {S : ℝ → Three → D → D} {s t r : ℝ}
variable {A B T U : D →ₗ[ℂ] D} {x y : D}
open Complex Physical Flux
variable {q : Action D} {χ : Fin 3} {i : Fin 2}

variable {C : Carrier G} {u v w z : C.H}
namespace Gaps.Expression
variable (b : Calculus G S q χ) (p : MatesOn G S q ⊤)
include b p

theorem charge_smooth (o : Bool) (i : Fin 2) (h : u ∈ C.smooth (q.lower 3)) :
    ∃ v ∈ C.smooth (q.lower 3), Linked C (variation q o i) u v := by
  obtain ⟨f,rfl,hf⟩ := h
  choose g hg _ using fun n => b.on_time p o i (hf n)
  exact ⟨g 0,⟨g,rfl,fun n => b.commute_linked p (charge o i) (hf n)
    (hg n) (hg (n+1))⟩,hg 0⟩

theorem invariant (a : Expression q A B) (h : u ∈ C.smooth (q.lower 3)) :
    ∃ v ∈ C.smooth (q.lower 3), Linked C A u v := by
  induction a generalizing u with
  | one =>
    refine ⟨u,h,(one.linked_iff b p).mpr ?_⟩
    exact fun _ => rfl
  | charge o i => exact charge_smooth b p o i h
  | add a c ia ic =>
    obtain ⟨v,hv,lv⟩ := ia h
    obtain ⟨w,hw,lw⟩ := ic h
    exact ⟨v+w,Submodule.add_mem _ hv hw,a.linked_add b p c lv lw⟩
  | smul z a ia =>
    obtain ⟨v,hv,lv⟩ := ia h
    exact ⟨z • v,Submodule.smul_mem _ _ hv,a.linked_smul b p lv z⟩
  | mul a c ia ic =>
    obtain ⟨v,hv,lv⟩ := ic h
    obtain ⟨w,hw,lw⟩ := ia hv
    exact ⟨w,hw,a.linked_mul b p c lw lv⟩

omit p in
lemma power (n : ℕ) : Expression q (q.lower 3 ^ n) (q.lower 3 ^ n) := by
  induction n with
  | zero => simpa using (one (q := q))
  | succ n ih =>
    simpa only [← pow_succ,← pow_succ'] using ih.mul (lower b.built 3)

theorem intersection :
    u ∈ C.smooth (q.lower 3) ↔
      ∀ A B, Expression q A B → ∃ v, Linked C A u v := by
  constructor
  · intro hu A B a
    obtain ⟨v,_,hv⟩ := a.invariant b p hu
    exact ⟨v,hv⟩
  intro ha
  choose f hf using fun n => ha _ _ (power b n)
  refine ⟨f,?_,fun n => ?_⟩
  · apply C.words.total.eq_of_inner_right ℂ
    intro x
    rw [← ((power b 0).linked_iff b p).mp (hf 0),pow_zero,Module.End.one_apply]
  · rw [(lower b.built 3).linked_iff b p]
    intro x
    rw [← ((power b n).linked_iff b p).mp (hf n),
      ← ((power b (n+1)).linked_iff b p).mp (hf (n+1)),pow_succ,Module.End.mul_apply]

end Gaps.Expression
end ChargeLimit.Heat
