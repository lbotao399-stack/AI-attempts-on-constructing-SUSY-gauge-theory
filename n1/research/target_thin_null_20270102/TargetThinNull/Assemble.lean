import TargetThinNull.Pieces

/-! A finite decomposition of the test gives zero remainder on the original separated list, with an empty lower polynomial. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetReconstruction.Periodic.WordN TargetReconstruction.Periodic TargetReconstruction.Periodic.Energy
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {d : ℕ → ℝ}
  {T : ℕ → Word V → ℂ} {W : Word V → ℂ} {v : V} {U : Set Space}
  {l : ℕ} {g : Fin l → Test} {f : Test} {L : List (Word V)} {P : Word V → Prop}

theorem exact_partition (v : V) (P : Word V → Prop) (per : PeriodicLaws o d T)
    (lim : Limits T W) (cp : IsCompact (closure U)) (ab : above U)
    (s : ∀ w ∈ L, safe U w) (b : tsupport f ⊆ U) (hg : ∀ j, tsupport (g j) ⊆ U)
    (e : f = ∑ j, g j) :
    discarded W (thetaPlus o) L P (remainderRow v f g) := by
  have r := remainder_legal v cp ab s b hg
  refine ⟨[],by simp [uses],r,by simp [legal],?_⟩
  intro w hw u hu
  rw [at_front per lim hu (r w hw),remainder_read]
  have k : ∀ t : Test, tsupport t ⊆ U → Disjoined ((v,t) :: (w ++ rf o u)) := by
    intro t ht
    exact TargetGenerationWords.join (future_insert v cp ab (s w hw) ht) (to_past o hu)
  have a := (partial_read per lim k hg Finset.univ).2
  rw [e,a,sub_self]
  rfl

end
end TargetThinNull

#print axioms TargetThinNull.exact_partition
