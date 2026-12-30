import SoftRank.Selection

/-! Pointwise stabilization at a successful candidate or at zero. -/
noncomputable section
namespace SoftRank
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology Matrix Finset
open XuGap.WardGram
variable {I X : Type} [Fintype I] [TopologicalSpace X]
   {M : Matrix I I ℂ} {u b : ℝ} {x y : I → ℂ}
variable {v : ℕ → I → ℂ} {i j : ℕ} {e : ℝ}

theorem successful (h : 0 < merit M u (v i)) :
    ∃ x, 1/2 < len x ∧ ∀ᶠ j : ℕ in atTop, search M u v j = x := by
  induction i generalizing v with
  | zero =>
    refine ⟨v 0,(candidate h).1,?_⟩
    filter_upwards [ramp_one h,eventually_gt_atTop 0] with j he hj
    cases j with
    | zero => exact (lt_irrefl _ hj).elim
    | succ j => simp [search,he,blend]
  | succ i ih =>
    by_cases b : 0 < merit M u (v 0)
    · refine ⟨v 0,(candidate b).1,?_⟩
      filter_upwards [ramp_one b,eventually_gt_atTop 0] with j he hj
      cases j with
      | zero => exact (lt_irrefl _ hj).elim
      | succ j => simp [search,he,blend]
    obtain ⟨z,hz,he⟩ := ih (v:=fun i => v (i+1)) h
    refine ⟨z,hz,?_⟩
    obtain ⟨N,hN⟩ := eventually_atTop.1 he
    refine eventually_atTop.2 ⟨N+1,?_⟩
    intro j hj
    cases j with
    | zero => omega
    | succ j =>
      rw [search,ramp_zero (le_of_not_gt b)]
      simpa [blend] using hN j (by omega)

theorem no_hit (h : ∀ i, merit M u (v i) ≤ 0) (j : ℕ) : search M u v j = 0 := by
  induction j generalizing v with
  | zero => rfl
  | succ j ih =>
    rw [search,ramp_zero (h 0),ih (v:=fun i => v (i+1)) (fun i => h _)]
    simp [blend]

def possible (M : Matrix I I ℂ) (u : ℝ) : Prop :=
  ∃ w : I → ℂ, 0 < merit M u w

def roster (I : Type) [Fintype I] := TopologicalSpace.denseSeq (I → ℂ)

theorem stable (M : Matrix I I ℂ) (u : ℝ) :
    ∃ x, (possible M u → 1/2 < len x) ∧
      ∀ᶠ j in atTop, search M u (roster I) j = x := by
  by_cases h : possible M u
  · have ho : IsOpen {x | 0 < merit M u x} :=
      isOpen_lt continuous_const (merit_input M u)
    obtain ⟨i,hi⟩ := (TopologicalSpace.denseRange_denseSeq (I → ℂ)).exists_mem_open ho h
    obtain ⟨x,hx,hj⟩ := successful (v:=roster I) (i:=i) (M:=M) (u:=u) hi
    exact ⟨x,fun _ => hx,hj⟩
  · exact ⟨0,fun e => (h e).elim,
      Eventually.of_forall (no_hit fun i => le_of_not_gt fun e => h ⟨roster I i,e⟩)⟩

#print axioms SoftRank.successful
#print axioms SoftRank.no_hit
#print axioms SoftRank.possible
#print axioms SoftRank.roster
#print axioms SoftRank.stable

end SoftRank
end
