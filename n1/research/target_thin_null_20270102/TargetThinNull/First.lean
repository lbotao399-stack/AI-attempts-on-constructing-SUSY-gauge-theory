import TargetThinVolume.Cell

/-! Keep the field equation in the first position. The reflection sign is already included in thetaPlus. No commutation of individual odd factors is required. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
open TargetReconstruction.Periodic.WordN TargetReconstruction.Periodic TargetReconstruction.Periodic.Energy
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {o : Ops V} {d : ℕ → ℝ} {T : ℕ → Word V → ℂ} {W : Word V → ℂ}
  {D E : SumOf V} {L : List (Word V)} {u w : Word V} {P : Word V → Prop}

theorem at_front (per : PeriodicLaws o d T) (lim : Limits T W)
    (f : future u) (b : ∀ t ∈ D, future (t.2 ++ w)) :
    TargetThinQuotient.scalar W (thetaPlus o) D w u =
      applySum W (extend D (w ++ rf o u)) := by
  induction D with
  | nil => simp [TargetThinQuotient.scalar,applySum,extend]
  | cons t R ih =>
    have g := future_entry per lim f (b t (List.mem_cons_self ..))
    specialize ih (fun v h => b v (List.mem_cons_of_mem _ h))
    simp only [TargetThinQuotient.scalar,applySum,extend,List.map_cons,List.sum_cons] at ih ⊢
    rw [g,List.append_assoc,ih]

theorem equal_at_front (per : PeriodicLaws o d T) (lim : Limits T W)
    (b : legal L D) (e : legal L E)
    (a : ∀ q : Word V, (∀ t ∈ D, Disjoined (t.2 ++ q)) →
      (∀ t ∈ E, Disjoined (t.2 ++ q)) →
      applySum W (extend D q) = applySum W (extend E q)) :
    equal W (thetaPlus o) L D E := by
  refine ⟨b,e,?_⟩
  intro w hw u f
  rw [at_front per lim f (b w hw),at_front per lim f (e w hw)]
  apply a
  · exact fun t ht => by simpa only [List.append_assoc] using
      TargetGenerationWords.join (b w hw t ht) (to_past o f)
  · exact fun t ht => by simpa only [List.append_assoc] using
      TargetGenerationWords.join (e w hw t ht) (to_past o f)

end
end TargetThinNull

#print axioms TargetThinNull.at_front
#print axioms TargetThinNull.equal_at_front
