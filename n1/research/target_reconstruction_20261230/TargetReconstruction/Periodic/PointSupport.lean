import TargetReconstruction.Periodic.Nodes

/-! # Separation and movement of compact supports -/

namespace TargetReconstruction.Periodic
open Matrix Complex MeasureTheory Filter Paper TargetReconstruction
open scoped Topology ContDiff SchwartzMap ComplexConjugate
noncomputable section

namespace Point
variable {V : Type}

variable {w w' : Word V} {d : ℕ → ℝ}

theorem timed (h : Decreasing w) : Timed w :=
  ⟨h.1, h.2.imp fun h => Or.inl h⟩

theorem bounded (h : Timed w) : ∃ C : ℝ, ∀ e ∈ w, ∀ x ∈ tsupport e.2, ‖x‖ ≤ C := by
  have H : ∀ᶠ C : ℝ in atTop, ∀ j : Fin w.length, ∀ x ∈ tsupport (w.get j).2, ‖x‖ ≤ C := by
    refine eventually_all.mpr fun j => ?_
    obtain ⟨C,hC⟩ := (h.1 _ (List.get_mem w j)).isCompact.isBounded.exists_norm_le
    filter_upwards [eventually_ge_atTop C] with t ht x hx
    exact (hC x hx).trans ht
  obtain ⟨C,hC⟩ := H.exists
  refine ⟨C,fun e he => ?_⟩
  obtain ⟨j,rfl⟩ := List.get_of_mem he
  exact hC j

set_option maxHeartbeats 600000 in
theorem margin (h : Timed w) : ∃ ε > 0, ε ≤ 1 ∧ w.Pairwise fun e f =>
    ∀ x ∈ tsupport e.2, ∀ y ∈ tsupport f.2, ε ≤ ‖x - y‖ := by
  have H : ∀ᶠ ε : ℝ in 𝓝[>] 0, w.Pairwise fun e f =>
      ∀ x ∈ tsupport e.2, ∀ y ∈ tsupport f.2, ε ≤ ‖x - y‖ := by
    simp only [List.pairwise_iff_get, eventually_all]
    intro i j hij
    · let K := tsupport (w.get i).2 ×ˢ tsupport (w.get j).2
      have hc : IsCompact K := (h.1 _ (List.get_mem w i)).isCompact.prod
        (h.1 _ (List.get_mem w j)).isCompact
      by_cases hn : K.Nonempty
      · obtain ⟨⟨x,y⟩,hxy,hmin⟩ := hc.exists_isMinOn hn
          (f := fun p => ‖p.1 - p.2‖) (by fun_prop)
        have hp : 0 < ‖x - y‖ := by
          apply norm_sub_pos_iff.mpr
          intro he
          rcases List.pairwise_iff_get.mp h.2 i j hij with hl|hl <;>
            have := hl x hxy.1 y hxy.2 <;> rw [he] at this <;> exact lt_irrefl _ this
        filter_upwards [Ioo_mem_nhdsGT hp] with ε hε a ha b hb
        have hm : ‖x-y‖ ≤ ‖a-b‖ := @hmin (a,b) ⟨ha,hb⟩
        exact le_trans hε.2.le hm
      · exact .of_forall fun _ a ha b hb => (hn ⟨(a,b),ha,hb⟩).elim
  obtain ⟨ε,hε,hp⟩ := (H.and (Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num))).exists
  exact ⟨ε,hp.1,hp.2.le,hε⟩

/-- Long periods separate all the supports, including their periodic copies. -/
theorem separate (hd : Tendsto d atTop atTop) (h : Timed w) :
    ∀ᶠ i in atTop, Separate (d i) w := by
  obtain ⟨C,hC⟩ := bounded h
  obtain ⟨ε,hε,h1,hm⟩ := margin h
  filter_upwards [hd.eventually (eventually_ge_atTop (2*C+1))] with i hi
  refine ⟨ε,hε,h.1,List.pairwise_iff_get.mpr fun j k hjk x hx y hy n => ?_⟩
  let p : Space := WithLp.toLp 2 fun μ => (n μ : ℝ)
  by_cases hn : ∀ μ, n μ = 0
  · have hp : p = 0 := by ext μ; simp [p,hn]
    change ε ≤ ‖x - y - d i • p‖
    rw [hp, smul_zero, sub_zero]
    exact List.pairwise_iff_get.mp hm j k hjk x hx y hy
  push Not at hn
  obtain ⟨μ,hμ⟩ := hn
  have hp : 1 ≤ ‖p‖ := by
    refine le_trans ?_ (PiLp.norm_apply_le p μ)
    change 1 ≤ ‖(n μ : ℝ)‖
    rw [Real.norm_eq_abs]
    exact_mod_cast (show (1:ℤ) ≤ |n μ| by have := abs_pos.mpr hμ; omega)
  have hx' := hC _ (List.get_mem w j) x hx
  have hy' := hC _ (List.get_mem w k) y hy
  have hl : d i ≤ ‖d i • p‖ := by
    rw [norm_smul, Real.norm_eq_abs]
    exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) hp)
  change ε ≤ ‖x - y - d i • p‖
  linarith [norm_sub_le x y, norm_sub_norm_le (d i • p) (x-y), norm_sub_rev (d i • p) (x-y)]

theorem half (hd : Tendsto d atTop atTop) (h : Timed w) :
    ∀ᶠ i in atTop, Separate (d i) w ∧ ∀ e ∈ w, ∀ x ∈ tsupport e.2, -(d i / 2) < x 3 := by
  obtain ⟨C,hC⟩ := bounded h
  filter_upwards [separate hd h, hd.eventually (eventually_gt_atTop (2*C))] with i hi ht
  refine ⟨hi,fun e he x hx => ?_⟩
  have ha := (PiLp.norm_apply_le x 3).trans (hC e he x hx)
  rw [Real.norm_eq_abs] at ha
  linarith [(abs_le.mp ha).1]

def move (a : Space) (w : Word V) : Word V := w.map fun e => (e.1,shift a e.2)

theorem moved (a : Space) (w : Word V) : List.Forall₂ (ShiftOf a) w (move a w) := by
  rw [move,List.forall₂_map_right_iff]
  exact List.forall₂_same.mpr fun _ _ => ⟨rfl, fun x => by simp [shift_apply]⟩

theorem eq_move {a : Space} (h : List.Forall₂ (ShiftOf a) w w') : w' = move a w := by
  induction h with
  | nil => rfl
  | @cons e f u v h _ ih =>
    rw [ih]; unfold move; rw [List.map_cons]
    congr 1
    exact Prod.ext h.1 (SchwartzMap.ext fun x => by simpa [shift_apply] using h.2 (x-a))

theorem shift_mem {a x : Space} {f : Test} (hx : x ∈ tsupport (shift a f)) :
    x-a ∈ tsupport f :=
  tsupport_comp_subset_preimage (⇑f) (f := fun y => y-a) (by fun_prop) hx

theorem timed_move (a : Space) (h : Timed w) : Timed (move a w) := by
  refine ⟨?_,List.pairwise_map.mpr (h.2.imp ?_)⟩
  · intro e he
    obtain ⟨e,he₀,rfl⟩ := List.mem_map.mp he
    refine HasCompactSupport.of_support_subset_isCompact
      ((h.1 e he₀).isCompact.image (continuous_id.add (continuous_const (y := a)))) ?_
    intro x hx
    exact ⟨x-a,shift_mem (a := a) (subset_tsupport _ hx),sub_add_cancel _ _⟩
  · intro e f hef
    rcases hef with h|h
    · left; intro x hx y hy
      simpa using h _ (shift_mem hx) _ (shift_mem hy)
    · right; intro x hx y hy
      simpa using h _ (shift_mem hx) _ (shift_mem hy)

theorem past_move (h : Timed w) : ∃ a, ∀ e ∈ move a w, ∀ x ∈ tsupport e.2, x 3 < 0 := by
  obtain ⟨C,hC⟩ := bounded h
  let a := -(C+1) • e₃
  refine ⟨a,fun e he x hx => ?_⟩
  obtain ⟨e,he₀,rfl⟩ := List.mem_map.mp he
  have ha := (PiLp.norm_apply_le (x-a) 3).trans (hC e he₀ _ (shift_mem hx))
  simp [a,e₃] at ha
  linarith [(abs_le.mp ha).2]

end Point
end
end TargetReconstruction.Periodic
