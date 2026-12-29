import TheoryShell

/-!
# A descending sequence of disjoint energy bands

No spectral multiplicity or isolation of a mass shell is assumed.
-/
noncomputable section
open Filter Topology Set
open scoped InnerProductSpace
namespace GoT.Physical
open GoT.Ward

variable {T : Theory}

theorem shells (h : SYM T) (M : Model T) :
    ∃ (d a : ℕ → ℝ) (v : ℕ → T.U.smooth), Tendsto d atTop (𝓝 (edge M)) ∧
      (∀ n, edge M < a n ∧ a n < d n ∧ ‖(v n : T.H)‖ = 1 ∧
        M.J.cut (a n) (v n) = 0 ∧ M.J.cut (d n) (v n) = v n) ∧
      ∀ i j, i < j → d j ≤ a i := by
  let D := {d : ℝ // edge M < d}
  have step : ∀ d : D, ∃ (a : ℝ) (v : T.U.smooth), edge M < a ∧ a < d.val ∧
      ‖(v : T.H)‖ = 1 ∧ M.J.cut a v = 0 ∧ M.J.cut d.val v = v := by
    intro d
    obtain ⟨a,p,q,v,r⟩ := shell h M d.property
    exact ⟨a,v,p,q,r⟩
  choose a v ha using step
  let top (n : ℕ) := edge M + 1/((n : ℝ)+1)
  have above (n) : edge M < top n := lt_add_of_pos_right _ (by positivity)
  let next (n : ℕ) (d : D) : D := ⟨min (a d) (top (n+1)), lt_min (ha d).1 (above _)⟩
  let d : ℕ → D := Nat.rec ⟨top 0, above 0⟩ next
  have cap (n : ℕ) : (d n).val ≤ top n := by
    cases n with
    | zero => exact le_rfl
    | succ n => exact min_le_right _ _
  have below (n : ℕ) : (d (n+1)).val ≤ a (d n) := min_le_left _ _
  have mono : Antitone (fun n => (d n).val) :=
    antitone_nat_of_succ_le fun n => (below n).trans (ha (d n)).2.1.le
  refine ⟨fun n => (d n).val, fun n => a (d n), fun n => v (d n), ?_, fun n => ha (d n),
    fun i j ij => (mono (show i + 1 ≤ j from ij)).trans (below i)⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun n => (d n).property.le) cap
  simpa [top] using tendsto_one_div_add_atTop_nhds_zero_nat.const_add (edge M)

theorem shell_ortho (b : Base T) {d a : ℝ} (h : d ≤ a) {x y : T.H}
    (hx : b.J.cut a x = 0) (hy : b.J.cut d y = y) :
    ⟪x,y⟫_ℂ = 0 := by
  have c := DFunLike.congr_fun (b.J.nested h) x
  rw [ContinuousLinearMap.mul_apply, hx, map_zero] at c
  rw [← hy, ← (b.J.cut_band d).hermitian, ← c, inner_zero_left]

#print axioms GoT.Physical.shells
#print axioms GoT.Physical.shell_ortho
end GoT.Physical
