import MassLift.Comparison

/-! Finite lists of running labels, without interchanging limits. -/
noncomputable section
namespace MassLift
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag
open LatticeDag.BoundsSplit LatticeDag.Compact
open XuGap.ActualFiniteSU2OverlapU01
variable {tr : Trajectory}
open Function
variable {R : Renormalization tr} {D : Notes tr} {k : ℕ}
/-- Finite linear combinations of fixed labels with controlled
coefficients. A coefficient can oscillate as the cutoff is removed. -/
inductive Moving : (ℕ → ℕ → Label) → Prop
  | fixed (V : Label) : Moving (fun _ _ => V)
  | add {v w} : Moving v → Moving w → Moving (fun i N => v i N + w i N)
  | scale {v z} : Controlled z → Moving v → Moving (fun i N => z i N • v i N)

def arrayGap (R : Renormalization tr) (D : Notes tr)
    (U : Fin k → ℕ → ℕ → Label) (f : Fin k → Test) (i N : ℕ) : ℂ :=
  gap R D (fun j => U j i N) f i N

theorem array_update (R : Renormalization tr) (D : Notes tr)
    (U : Fin k → ℕ → ℕ → Label) (f : Fin k → Test) (a : Fin k)
    (v : ℕ → ℕ → Label) (i N : ℕ) :
    arrayGap R D (update U a v) f i N =
    gap R D (update (fun j => U j i N) a (v i N)) f i N := by
  unfold arrayGap
  congr 1
  funext j
  by_cases e : j = a
  · subst j
    simp
  · simp [update_of_ne e]

theorem move_one (U : Fin k → ℕ → ℕ → Label) (f : Fin k → Test) (a : Fin k)
    (h : ∀ V : Label, Vanish (arrayGap R D (update U a (fun _ _ => V)) f))
    {v : ℕ → ℕ → Label} (hv : Moving v) :
    Vanish (arrayGap R D (update U a v) f) := by
  induction hv with
  | fixed V => exact h V
  | add _ _ ih ik =>
    apply (ih.add ik).congr
    exact Eventually.of_forall fun i => Eventually.of_forall fun N => by
      simp only [array_update, gap, corr_add_left]
      ring
  | scale b _ ih =>
    apply (ih.scale b).congr
    exact Eventually.of_forall fun i => Eventually.of_forall fun N => by
      simp only [array_update, gap, corr_smul_left, mul_sub]

theorem move_many (f : Fin k → Test) (h : ∀ V : Fin k → Label, Vanish (gap R D V f))
    (s : Finset (Fin k)) (U : Fin k → ℕ → ℕ → Label)
    (hu : ∀ j ∈ s, Moving (U j)) (h0 : ∀ j ∉ s, ∃ V : Label, U j = fun _ _ => V) :
    Vanish (arrayGap R D U f) := by
  induction s using Finset.induction_on generalizing U with
  | empty =>
    choose V hV using fun j => h0 j (Finset.not_mem_empty _)
    rw [show U = fun j _ _ => V j from funext hV]
    exact h V
  | @insert a s ha ih =>
    have result : ∀ V : Label, Vanish (arrayGap R D (update U a (fun _ _ => V)) f) := by
      intro V
      apply ih
      · intro j hj
        have jne : j ≠ a := by rintro rfl; exact ha hj
        rw [update_of_ne jne]
        exact hu j (Finset.mem_insert_of_mem hj)
      · intro j hj
        by_cases e : j = a
        · subst j
          exact ⟨V, update_self _ _ _⟩
        · rw [update_of_ne e]
          exact h0 j (by simp [e, hj])
    have key := move_one U f a result (hu a (Finset.mem_insert_self _ _))
    rwa [update_eq_self] at key

theorem moving_compare (span : Submodule.span ℂ D.G = ⊤) (hs : ScalarCentred D)
    (h : MassComparison R (tiedScalar R D) D)
    (U : Fin k → ℕ → ℕ → Label) (hu : ∀ j, Moving (U j))
    {f : Fin k → Test} (hf : Apart f) : Vanish (arrayGap R D U f) :=
  move_many f (fun V => compare span hs h V hf) Finset.univ U
    (fun j _ => hu j) (by simp)

#print axioms MassLift.Moving
#print axioms MassLift.arrayGap
#print axioms MassLift.array_update
#print axioms MassLift.move_one
#print axioms MassLift.move_many
#print axioms MassLift.moving_compare

end MassLift
end
