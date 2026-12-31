import TargetReconstruction.AlgebraFromLower.Nodes
import TargetReconstruction.MomentumFromLower.Pass

namespace TargetReconstruction.LowerAlgebra
open Paper Lower.Passage

namespace A_Small

/-- Replace one outside field while keeping the middle label fixed. -/
theorem replaceSide {V : Type} [AddCommGroup V] [Module ℂ V] {W : Word V → ℂ}
    {M : Submodule ℂ V} (approx : Approximated W M) (x : V × Test) (p s : Word V)
    (hd : Disjoined (p ++ x :: s)) (bad : ¬ LabelsIn M (p ++ s))
    (ih : ∀ a b, count M (a ++ b) < count M (p ++ s) →
      Disjoined (a ++ x :: b) → W (a ++ x :: b) = 0) :
    W (p ++ x :: s) = 0 := by
  classical
  unfold LabelsIn at bad
  push Not at bad
  obtain ⟨e,he,ne⟩ := bad
  obtain ⟨a,b,P,S,rfl,rfl,split,cut⟩ := splitOutside he
  obtain ⟨l,r,eq⟩ := cut x
  rw [eq,List.append_assoc,List.singleton_append] at hd
  have off : Away (tsupport ⇑(0 : Test)) (l ++ e :: r) := by
    change Away (tsupport (0 : Space → ℂ)) _
    rw [tsupport_zero]
    intro y _
    exact Set.disjoint_left.mpr fun _ h _ => h.elim
  obtain ⟨U,ho,hu,hb,_⟩ := room hd off
  have zero : Controlled W U (fun _ => 0) := by
    refine ⟨[],by simp,fun ε hε => ⟨ε,hε,fun _ _ _ => ?_⟩⟩
    simpa [evalSum] using hε.le
  rw [eq]
  apply transfer (e := e) approx (slot.mp hd).2.1 ho hu (atom hb) zero
  intro z hz
  rw [← eq]
  apply ih
  · rw [split,split]
    have h := countZero hz.2.1
    simp [count,List.countP_append,ne] at h ⊢
    omega
  · rw [eq]
    exact insertWord hb hz

end A_Small

theorem sideNode : SideNode := by
  intro V _ _ W M A approx van u u' v f hv _ hd
  have all (n : ℕ) : ∀ p s : Word V, count M (p ++ s) = n →
      Disjoined (p ++ (A v,f) :: s) → W (p ++ (A v,f) :: s) = 0 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro p s eq h
      by_cases hl : LabelsIn M (p ++ s)
      · exact van p s v f hv hl (relabel h)
      · exact A_Small.replaceSide approx (A v,f) p s h hl
          (fun a b lt => ih _ (lt.trans_eq eq) a b rfl)
  exact all _ u u' rfl (relabel hd)

end TargetReconstruction.LowerAlgebra
