import TargetReconstruction.Statements.SourceRecursion

namespace TargetReconstruction.Recursion

universe u

/-- Recombining the two coordinates gives the exact block step. -/
theorem exactStep : ExactStep.{u} := by
  intro ι _ A X N hr hX start Y I hI
  constructor
  · intro s hs
    rcases lt_or_ge s (A.r I) with hlow | h
    · exact Y.G_low I hI s hlow hs
    rw [Y.G_eq I hI s h hs.le, Y.Q_eq I hI s h hs,
      Y.G_eq I hI (s + 1) (Nat.le_succ_of_le h) hs,
      Y.v_succ I hI s h hs, map_add, hX.step_lift I hI s h hs, map_sub]
    abel
  · rw [Y.G_eq I hI N (hr I hI) le_rfl, Y.Q_top I hI, zero_add]

/-- Follow the downward step below a cutoff and use the given values from there on. -/
private noncomputable def sol_down (E : ℕ → Type u) (n : ℕ) (base : ∀ s, E s)
    (step : ∀ s, E (s + 1) → E s) (s : ℕ) : E s :=
  if _h : s < n then step s (sol_down E n base step (s + 1)) else base s
termination_by n - s
decreasing_by omega

variable {ι : Type} (X : Maps.{u} ι)

/-- Propagate the start vector upward, using zero below the reference level. -/
private noncomputable def sol_up (I : Finset ι) (r : ℕ) (x : X.V r I)
    (z : ∀ s, X.V s I) (s : ℕ) : X.V s I :=
  if h : r ≤ s then
    Nat.leRec (motive := fun t _ => X.V t I) x (fun ⦃t⦄ _ v => X.R t I (v - z t)) h
  else 0

/-- Assemble the responses to prescribed forcing by recursion on set cardinality. -/
private theorem sol_assemble (hX : X.Triangular)
    (F : ∀ I, (∀ s, X.E s I) → ∀ s, X.E s I) :
    ∃ G : ∀ s I, X.E s I, ∀ I s, G s I = F I (fun t => X.P t I (G (t + 1))) s := by
  let B := fun I => ∀ s, X.E s I
  let wf := (measure (fun I : Finset ι => I.card)).wf
  let build := fun I (prev : ∀ J : Finset ι, J.card < I.card → B J) =>
    F I (fun t => X.P t I (fun J => if h : J.card < I.card then prev J h (t + 1) else 0))
  let g : ∀ I, B I := wf.fix (C := B) build
  refine ⟨fun s I => g I s, ?_⟩
  intro I s
  refine (congrFun (wf.fix_eq (C := B) build I) s).trans ?_
  apply congrArg (fun p => F I p s)
  funext t
  apply hX t I
  intro J _ hJ
  exact dif_pos (Finset.card_lt_card hJ)

/-- Solve the downward and upward equations for each set with its triangular forcing. -/
theorem recursionExists : RecursionExists.{u} := by
  intro ι _ _ A X N _ hX start
  let Q := fun I (p : ∀ s, X.E s I) =>
    sol_down (fun s => X.E s I) N (fun _ => 0) (fun s q =>
      let a := X.T s I q + p s
      a - X.D s I (X.S s I a))
  let z := fun I (p : ∀ s, X.E s I) (s : ℕ) =>
    X.S s I (X.T s I (Q I p (s + 1)) + p s)
  let v := fun I p => sol_up X I (A.r I) (start I) (z I p)
  let F := fun I (p : ∀ s, X.E s I) =>
    sol_down (fun s => X.E s I) (A.r I)
      (fun s => if s ≤ N then Q I p s + X.D s I (v I p s) else 0)
      (fun s g => X.T s I g + p s)
  obtain ⟨G, hG⟩ := sol_assemble X hX F
  let p := fun I t => X.P t I (G (t + 1))
  refine ⟨{
    G := G
    Q := fun s I => Q I (p I) s
    z := fun s I => z I (p I) s
    v := fun s I => v I (p I) s
    Q_top := ?_
    z_eq := ?_
    Q_eq := ?_
    v_start := ?_
    v_succ := ?_
    G_eq := ?_
    G_low := ?_
  }⟩
  · intro I _
    unfold Q
    rw [sol_down, dif_neg (lt_irrefl N)]
  · intro I _ s _ _
    rfl
  · intro I _ s _ hs
    unfold Q
    rw [sol_down, dif_pos hs]
  · intro I _
    unfold v sol_up
    rw [dif_pos le_rfl, Nat.leRec_self]
  · intro I _ s h _
    unfold v sol_up
    rw [dif_pos (Nat.le_succ_of_le h), dif_pos h, Nat.leRec_succ _ _ h]
  · intro I _ s h hs
    rw [hG I s]
    unfold F
    rw [sol_down, dif_neg (not_lt.mpr h), if_pos hs]
  · intro I _ s h _
    rw [hG I s, hG I (s + 1)]
    unfold F
    rw [sol_down, dif_pos h]

example : ExactStep.{u} := exactStep.{u}
example : RecursionExists.{u} := recursionExists.{u}

#print axioms exactStep
#print axioms recursionExists

end TargetReconstruction.Recursion
