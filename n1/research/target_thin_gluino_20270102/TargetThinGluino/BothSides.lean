import TargetThinGluino.Clearance
import TargetThinGluino.WordReach

/-! One torus margin excludes an equation row from every spectator on both sides, including winding terms and seam images. -/

namespace TargetThinGluino
noncomputable section
open Paper Matrix MeasureTheory TargetReconstruction TargetGenerationWords TargetThinVolume
open scoped Matrix.Norms.L2Operator ComplexOrder SchwartzMap
variable {p : ℕ → ℝ} {K : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Paper.Field Paper.Field ℂ}
  {X : RawArray p K Z} {m n : ℕ} {c : SU2 → ℝ} {β : ℝ}

theorem side_separation {d δ : ℝ} {l w : Word X.R} {v : X.R} {f : Test}
    (hs : Apart d δ (l ++ (v,f) :: w)) :
    ∀ e ∈ l ++ w, splitSupport d δ f e.2 := by
  have h := List.pairwise_append.mp hs.2
  intro e he
  rcases List.mem_append.mp he with he | he
  · exact splitSupport.symm (h.2.2 _ he _ List.mem_cons_self)
  · exact (List.pairwise_cons.mp h.2.1).1 _ he

theorem exclude {δ : ℝ} {l w : Word X.R} {v : X.R} {f : Test}
    {b : Bool} {x : Lattice (K m n)} {i : Component (K m n)} {r t : ℕ}
    (hd : 0 < p m) (hs : Apart (p m) δ (l ++ (v,f) :: w))
    (hr : ∀ e ∈ l ++ w, reaches X r e.1)
    (hx : wrapped (p m) b f (position (p m / K m n) x) ≠ 0)
    (hi : distance i.1 x ≤ t) (hk : 2 * (p m / K m n) * (t + (r:ℝ)) < δ) :
    notSeen X m n i (l ++ w) := by
  intro e he y b' hy
  apply hr e he
  exact far_slot hd (side_separation hs e he) hx hy hi hk

theorem both_absent {l w : Word X.R} {i : Component (K m n)}
    (hs : notSeen X m n i (l ++ w)) (U : Links (K m n)) :
    absent i (insertion X m n l U) ∧ absent i (insertion X m n w U) :=
  ⟨absent_wrapped (fun e he => hs e (List.mem_append_left _ he)) U,
   absent_wrapped (fun e he => hs e (List.mem_append_right _ he)) U⟩

end
end TargetThinGluino

#print axioms TargetThinGluino.side_separation
#print axioms TargetThinGluino.exclude
#print axioms TargetThinGluino.both_absent
