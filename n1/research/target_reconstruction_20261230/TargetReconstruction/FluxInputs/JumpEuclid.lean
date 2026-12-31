import TargetReconstruction.FluxInputs.JumpIntegral
open Complex MeasureTheory Filter Set Paper Function
open scoped Topology ContDiff
noncomputable section
namespace TargetReconstruction.Flux.Jump
variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V} {G : Points V}
  {T : Theory V} {k : ℕ}

variable {i : Fin k} {J : V} {p : P k} {s t a : ℝ} {y : Space}

/-- Tube membership at Euclidean points forces strict time ordering. -/
theorem ordered_of_tube {x : Fin k → Space} (h : euclidean x ∈ tube k) :
    StrictAnti (fun n => x n 3) := by
  intro m n hmn
  have := (h m n hmn).1
  simp [euclidean] at this
  linarith

/-- The events in the complex line are Euclidean at real parameter values. -/
theorem euclid_ins (j : Fin (k+1)) (x : Fin k → Space) (t : ℝ) (ξ : X) :
    euclidean (ins j (mk t ξ) x) = ins j (ev ξ t) (euclidean x) := by
  funext n μ
  rcases Fin.eq_self_or_eq_succAbove j n with rfl|⟨m,rfl⟩
  · simp only [euclidean,ins,Fin.insertNth_apply_same]
    induction μ using Fin.lastCases with
    | last => simp [show Fin.last 3 = 3 from rfl]
    | cast j => simp [show j.castSucc ≠ 3 from Fin.castSucc_ne_last j]
  · simp [euclidean,ins]

/-- At ordered points the insertion agrees with the current at the front of the word. -/
theorem euclid_order (E : Euclidean o G) (C : Continues T G) (hJ : o.par J = -J)
    (j : Fin (k+1)) (x : Fin k → Space) (u : Fin k → V) (t : ℝ) (ξ : X)
    (ht : ins j (ev ξ t) (euclidean x) ∈ tube (k+1)) :
    T.continued (ins j J u) (ins j (ev ξ t) (euclidean x)) =
      G (k+1) (Fin.cons (mk t ξ) x) (Fin.cons J (pre o j u)) := by
  rw [← euclid_ins] at ht ⊢
  have h := ordered_of_tube ht
  rw [C _ _ _ (fun _ _ h' => h h')]
  exact move_all E hJ _ _ _ _ (fun _ _ e => h.injective (congrArg (fun z : Space => z 3) e))

/-- Both possible time orders give the same prefix in the Euclidean integral. -/
theorem euclid_val (E : Euclidean o G) (C : Continues T G) (hJ : o.par J = -J)
    (hi : p i = fun μ => (y μ : ℂ)) (u : Fin k → V) (ξ : X)
    (hr : Room i (curve p s t a)) (hg : gap i (curve p s t a) ≠ 0) :
    valAt o T J i u p s a (t,ξ) =
    G (k+1) (Fin.cons (mk (t+a*s) ξ) (base p + a • drift p))
      (Fin.cons J (pre o i.castSucc u)) := by
  have h := orders hr (along_flat hi _ _ _) ξ
  change joined o T J i u (curve p s t a) ξ = _
  rcases hg.lt_or_gt with e|e
  · have hh := h.2 e
    rw [joined, if_neg e.not_gt, if_pos e, rightOf]
    simp only [curve, along_real, ← ofReal_mul, ← ofReal_add] at hh ⊢
    rw [euclid_order E C hJ _ _ _ _ _ hh, pre_right]
  · have hh := h.1 e
    rw [joined, if_pos e, leftOf]
    simp only [curve, along_real, ← ofReal_mul, ← ofReal_add] at hh ⊢
    exact euclid_order E C hJ _ _ _ _ _ hh

/-- A sufficiently thin real interval keeps the other times outside the plateau. -/
theorem other_times (hr : Room i (curve p s t a)) (n : Fin k) (hn : n ≠ i) :
    (base p + a • drift p) n 3 ≠ t + a*s := by
  have h := hr.2
  simp only [curve,along_real] at h
  rcases lt_or_gt_of_ne hn with l|r
  · have v := (h.1 n l).1
    simp [euclidean] at v
    simp; linarith
  · have v := (h.2 n r).1
    simp [euclidean] at v
    simp; linarith

end TargetReconstruction.Flux.Jump
end
