import TargetThinNull.First

/-! A centered polynomial is tested against a whole disjoint word. Its vacuum mean is shared by every spectator, even for an empty sum. -/

namespace TargetThinNull
noncomputable section
open Matrix Paper TargetReconstruction TargetGenerationWords
open TargetThinQuotient TargetThinVolume Filter Topology
open scoped ComplexConjugate SchwartzMap ContDiff ComplexOrder
variable {V : Type} [AddCommGroup V] [Module ℂ V]
  {o : Ops V} {d : ℕ → ℝ} {T : ℕ → Word V → ℂ} {W : Word V → ℂ}
  {D E : SumOf V} {L : List (Word V)} {u w : Word V} {P : Word V → Prop}

def nullAt {A : Type} (F : Word A → ℂ) (Y : SumOf A) : Prop :=
  ∀ q : Word A, Disjoined q → (∀ t ∈ Y, Disjoined (t.2 ++ q)) →
    applySum F (extend Y q) = applySum F Y * F q

theorem number (per : PeriodicLaws o d T) (lim : Limits T W)
    (a : nullAt W D) (b : legal L D) (f : ∀ w ∈ L, future w) :
    equal W (thetaPlus o) L D [(applySum W D, [])] := by
  apply equal_at_front per lim b
  · simpa [legal] using f
  intro q h e
  have k : Disjoined q := by simpa using e
  simpa [applySum,extend] using a q k h

theorem discard (per : PeriodicLaws o d T) (lim : Limits T W)
    (a : nullAt W D) (b : legal L D) (f : ∀ w ∈ L, future w) (p : P []) :
    discarded W (thetaPlus o) L P D :=
  ⟨[(applySum W D, [])],by simpa [uses] using p,number per lim a b f⟩

end
end TargetThinNull

#print axioms TargetThinNull.nullAt
#print axioms TargetThinNull.number
#print axioms TargetThinNull.discard
