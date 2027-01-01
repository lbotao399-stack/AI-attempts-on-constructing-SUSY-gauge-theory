import TargetBareDifferences.Frame

/-! Images of unoriented bonds under the actual pullback about the gluino site. -/

namespace TargetBareDifferences
noncomputable section
open Matrix Paper TargetReconstruction

variable {M : Mat}

def tip (e : Edge) : Point := e.1 + Pi.single e.2 1

def moved (g : Frame M) (e : Edge) : Edge :=
  (aboutOne M (if g.sign e.2 = 1 then e.1 else tip e), g.perm e.2)

theorem origin (y : Point) : aboutOne 1 y = y := by
  funext i
  simp [aboutOne]

theorem back (g : Frame M) (y : Point) : aboutOne Mᵀ (aboutOne M y) = y := by
  rw [BareTurned.about_mul, g.pre, origin]

theorem forth (g : Frame M) (y : Point) : aboutOne M (aboutOne Mᵀ y) = y := by
  rw [BareTurned.about_mul, g.post, origin]

theorem about_inj (g : Frame M) : Function.Injective (aboutOne M) :=
  Function.LeftInverse.injective (back g)

theorem edge_inj (g : Frame M) : Function.Injective (moved g) := by
  rintro ⟨x,i⟩ ⟨y,j⟩ h
  obtain rfl := g.perm.injective (congrArg Prod.snd h : g.perm i = g.perm j)
  have e := about_inj g (congrArg Prod.fst h)
  simp only [tip] at e
  split at e <;> simp_all

theorem edge_onto (g : Frame M) : Function.Surjective (moved g) := by
  rintro ⟨x,j⟩
  obtain ⟨i,rfl⟩ := g.perm.surjective j
  by_cases h : g.sign i = 1
  · exact ⟨(aboutOne Mᵀ x,i), by simp [moved, h, forth g]⟩
  · exact ⟨(aboutOne Mᵀ x - Pi.single i 1,i), by simp [moved, tip, h, forth g]⟩

theorem step_forward (g : Frame M) (e : Edge) (h : g.sign e.2 = 1) :
    aboutOne M (tip e) = aboutOne M e.1 + Pi.single (g.perm e.2) 1 := by
  rw [tip, BareTurned.about_step, fixed_col g, h]

theorem step_backward (g : Frame M) (e : Edge) (h : g.sign e.2 = -1) :
    aboutOne M (tip e) = aboutOne M e.1 - Pi.single (g.perm e.2) 1 := by
  rw [tip, BareTurned.about_step, fixed_col g, h, sub_eq_add_neg]
  congr 1
  funext k
  simp [Pi.single_apply]
  split <;> simp

def incident (z : Point) (e : Edge) : Prop := z = e.1 ∨ z = tip e

theorem moved_incident (g : Frame M) (z : Point) (e : Edge) :
    incident (aboutOne M z) (moved g e) ↔ incident z e := by
  have both (x y : Point) : aboutOne M x = aboutOne M y ↔ x = y := (about_inj g).eq_iff
  rcases g.unit e.2 with h|h
  · change aboutOne M z = (moved g e).1 ∨
      aboutOne M z = (moved g e).1 + Pi.single (g.perm e.2) 1 ↔ _
    simp only [moved, h, if_true, ← step_forward g e h, incident, both]
  · change aboutOne M z = (moved g e).1 ∨
      aboutOne M z = (moved g e).1 + Pi.single (g.perm e.2) 1 ↔ _
    have ee := step_backward g e h
    have es : aboutOne M (tip e) + Pi.single (g.perm e.2) 1 = aboutOne M e.1 :=
      sub_eq_iff_eq_add.mp ee.symm |>.symm
    simp [moved, h, es, incident, both, or_comm]

theorem read_pull (g : Frame M) (U V : Links) :
    PulledBack M U V ↔ ∀ e, V e =
      if g.sign e.2 = 1 then U (moved g e) else (U (moved g e))⁻¹ := by
  constructor
  · rintro h ⟨y,i⟩
    rcases g.unit i with hi | hi
    · simpa [moved, hi] using
        (h y i (g.perm i)).1 (by simp [g.entry, hi])
    · simpa [moved, hi, tip] using
        (h y i (g.perm i)).2 (by simp [g.entry, hi])
  · intro h y i l
    by_cases hl : l = g.perm i
    · subst l
      rcases g.unit i with hi | hi <;>
        simp [g.entry, hi, h (y,i), moved, tip]
    · simp [g.entry, hl]

end
end TargetBareDifferences

#print axioms TargetBareDifferences.tip
#print axioms TargetBareDifferences.moved
#print axioms TargetBareDifferences.origin
#print axioms TargetBareDifferences.back
#print axioms TargetBareDifferences.forth
#print axioms TargetBareDifferences.about_inj
#print axioms TargetBareDifferences.edge_inj
#print axioms TargetBareDifferences.edge_onto
#print axioms TargetBareDifferences.step_forward
#print axioms TargetBareDifferences.step_backward
#print axioms TargetBareDifferences.incident
#print axioms TargetBareDifferences.moved_incident
#print axioms TargetBareDifferences.read_pull
