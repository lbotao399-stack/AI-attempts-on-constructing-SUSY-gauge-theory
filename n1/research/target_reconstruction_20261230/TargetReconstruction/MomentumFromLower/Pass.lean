import TargetReconstruction.MomentumFromLower.PassA

/-! # Passage to arbitrary labels, first at the center and then outside -/

namespace TargetReconstruction.Lower
open Filter Paper TargetReconstruction TargetReconstruction.Words
open scoped Topology
noncomputable section
namespace Passage

variable {V : Type} [AddCommGroup V] [Module ℂ V] {W : Word V → ℂ}
  {M : Submodule ℂ V} {Θ : Fin 4 → Fin 4 → V} {σ : Fin 4}
  {v : V} {f χ : Test} {p s : Word V}

def Law (W : Word V → ℂ) (Θ : Fin 4 → Fin 4 → V) (σ : Fin 4)
    (χ : Test) (v : V) (f : Test) (p s : Word V) : Prop :=
  flux W Θ σ χ (p ++ (v,f) :: s) = W (p ++ (v,der σ f) :: s)

theorem center (m : MoveLaw W) (wf : WordFlux W M Θ) (approx : Approximated W M)
    (hf : HasCompactSupport f) (hc : HasCompactSupport χ) (one : tsupport f ⊆ zone χ)
    (hd : Disjoined (p ++ s)) (off : Away (tsupport χ) (p ++ s)) (hl : LabelsIn M (p ++ s)) :
    Law W Θ σ χ v f p s := by
  obtain ⟨U,ho,hu,hz⟩ := normal_exists_closure_subset (isClosed_tsupport _) isOpen_interior one
  have hb : Beside U (p ++ s) :=
    ⟨hd,fun e he => (off e he).mono_left (hz.trans (zoneSub _))⟩
  have d : Disjoined (p ++ [(v,f)] ++ s) := by
    rw [List.append_assoc,List.singleton_append]
    exact slot.mpr ⟨hd,hf,fun e he => (off e he).mono_left (one.trans (zoneSub _))⟩
  have zero : Controlled W U (fun _ => 0) := by
    refine ⟨[],by simp,fun ε hε => ⟨ε,hε,fun _ _ _ => ?_⟩⟩
    simpa [evalSum] using hε.le
  suffices h : flux W Θ σ χ (p ++ [(v,f)] ++ s) =
      ((moves σ [(v,f)]).map fun x => W (p ++ x ++ s)).sum by
    simpa [Law,moves] using h
  apply (moveEq m σ χ d).mpr
  apply transfer (e := (v,f)) approx hf ho hu (outside hb hc off hz) zero
  intro z h
  have dz := insertWord hb h
  apply (moveEq m σ χ dz).mp
  apply wf
  · simp only [LabelsIn,List.forall_mem_append] at hl ⊢
    exact ⟨⟨hl.1,h.2.1⟩,hl.2⟩
  · exact dz
  · exact ⟨hc,fun a ha x hx => mem_interior_iff_mem_nhds.mp
      (hz (subset_closure (h.2.2 a ha hx))),off⟩

/-- The shell and the differentiated center can both stand outside the new region. -/
theorem sideContexts {U : Set Space} (hf : HasCompactSupport f) (hc : HasCompactSupport χ)
    (one : tsupport f ⊆ zone χ) (hb : Beside U (p ++ s)) (off : Away (tsupport χ) (p ++ s))
    (sep : Disjoint (closure U) (tsupport χ)) (v : V) (σ : Fin 4) (Θ : Fin 4 → Fin 4 → V) :
    Beside U (p ++ (v,der σ f) :: s) ∧
    ∀ μ, Beside U ((Θ μ σ,der μ χ) :: (p ++ (v,f) :: s)) := by
  have hfχ := one.trans (zoneSub _)
  have b : Beside U (p ++ (v,f) :: s) :=
    besideSlot hb hf (fun a ha => (off a ha).mono_left hfχ) (sep.mono_right hfχ)
  refine ⟨smaller b (derSub _ _),fun μ => ?_⟩
  apply besideSlot (p := []) (s := p ++ (v,f) :: s) (e := (Θ μ σ,der μ χ)) b
    (IsCompact.of_isClosed_subset hc (isClosed_tsupport _) (derSub μ χ)) _ (sep.mono_right (derSub _ _))
  change Away (tsupport (der μ χ)) (p ++ (v,f) :: s)
  have h : Away (tsupport (der μ χ)) (p ++ s) :=
    fun a ha => (off a ha).mono_left (derSub _ _)
  simp only [Away,List.forall_mem_append,List.forall_mem_cons] at h ⊢
  exact ⟨h.1,((zoneDer χ μ).mono_left one).symm,h.2⟩

open scoped Classical in
def count (M : Submodule ℂ V) (w : Word V) := w.countP fun a => decide (a.1 ∉ M)

theorem countZero {w : Word V} (h : LabelsIn M w) : count M w = 0 := by
  simp [count,List.countP_eq_zero,LabelsIn] at h ⊢
  exact h

/-- Split out one outside field, leaving the position of the center fixed. -/
theorem splitOutside {e : V × Test} (he : e ∈ p ++ s) :
    ∃ (a b : Word V) (P S : Word V → Word V),
      P [e] = p ∧ S [e] = s ∧ (∀ z, P z ++ S z = a ++ z ++ b) ∧
      ∀ x : V × Test, ∃ l r : Word V, ∀ z, P z ++ x :: S z = l ++ z ++ r := by
  rcases List.mem_append.mp he with hp|hs
  · obtain ⟨a,b,rfl⟩ := List.append_of_mem hp
    refine ⟨a,b ++ s,(fun z => a ++ z ++ b),(fun _ => s),by simp,rfl,
      fun z => by simp,fun x => ⟨a,b ++ x :: s,fun z => by simp⟩⟩
  · obtain ⟨a,b,rfl⟩ := List.append_of_mem hs
    refine ⟨p ++ a,b,(fun _ => p),(fun z => a ++ z ++ b),rfl,by simp,
      fun z => by simp,fun x => ⟨p ++ x :: a,b,fun z => by simp⟩⟩

theorem side (approx : Approximated W M) (hf : HasCompactSupport f)
    (hc : HasCompactSupport χ) (one : tsupport f ⊆ zone χ)
    (hd : Disjoined (p ++ s)) (off : Away (tsupport χ) (p ++ s))
    (bad : ¬ LabelsIn M (p ++ s))
    (ih : ∀ p' s', count M (p' ++ s') < count M (p ++ s) →
      Disjoined (p' ++ s') → Away (tsupport χ) (p' ++ s') → Law W Θ σ χ v f p' s') :
    Law W Θ σ χ v f p s := by
  classical
  unfold LabelsIn at bad
  push Not at bad
  obtain ⟨e,he,ne⟩ := bad
  obtain ⟨a,b,P,S,rfl,rfl,split,cut⟩ := splitOutside he
  rw [split,List.append_assoc,List.singleton_append] at hd off
  obtain ⟨U,ho,hu,hb,sep⟩ := room hd off
  have empty : P [] ++ S [] = a ++ b := by simp [split]
  have h0 : Beside U (P [] ++ S []) := empty.symm ▸ hb
  have o0 : Away (tsupport χ) (P [] ++ S []) := by
    rw [empty]
    simp only [Away,List.forall_mem_append,List.forall_mem_cons] at off ⊢
    exact ⟨off.1,off.2.2⟩
  obtain ⟨d,sh⟩ := sideContexts hf hc one h0 o0 sep v σ Θ
  have lhs : Controlled W U (fun z => flux W Θ σ χ (P z ++ (v,f) :: S z)) := by
    obtain ⟨l,r,eq⟩ := cut (v,f)
    apply fourSum (fun μ z => W ((Θ μ σ,der μ χ) :: (P z ++ (v,f) :: S z)))
    intro μ
    have h := sh μ
    simp only [eq,List.append_nil] at h ⊢
    exact atom (p := (Θ μ σ,der μ χ)::l) (s := r) h
  have rhs : Controlled W U (fun z => W (P z ++ (v,der σ f) :: S z)) := by
    obtain ⟨l,r,eq⟩ := cut (v,der σ f)
    simp only [eq,List.append_nil] at d ⊢
    exact atom d
  apply transfer (e := e) approx (slot.mp hd).2.1 ho hu lhs rhs
  intro z hz
  apply ih
  · rw [split,split]
    have hz' := countZero hz.2.1
    simp [count,List.countP_append,List.countP_cons,ne] at hz' ⊢
    omega
  · rw [split]
    exact insertWord hb hz
  · rw [split]
    have oz : Away (tsupport χ) z := fun x hx =>
      sep.symm.mono_right ((hz.2.2 x hx).trans subset_closure)
    rw [empty] at o0
    simp only [Away,List.forall_mem_append] at o0 ⊢
    exact ⟨⟨o0.1,oz⟩,o0.2⟩

end Passage

open Passage in
theorem passNode : PassNode := by
  intro V _ _ W M Θ m wf approx p s v f χ σ _ hd ha
  obtain ⟨d,hf,_⟩ := slot.mp hd
  have one : tsupport f ⊆ zone χ := fun x hx =>
    mem_interior_iff_mem_nhds.mpr (ha.one (v,f) List.mem_cons_self x hx)
  have all (n : ℕ) : ∀ a b : Word V, count M (a ++ b) = n →
      Disjoined (a ++ b) → Away (tsupport χ) (a ++ b) → Law W Θ σ χ v f a b := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro a b eq h off
      by_cases hl : LabelsIn M (a ++ b)
      · exact center m wf approx hf ha.compact one h off hl
      · exact side approx hf ha.compact one h off hl
          (fun a' b' lt => ih _ (lt.trans_eq eq) a' b' rfl)
  exact all _ p s rfl d ha.off

end
end TargetReconstruction.Lower
