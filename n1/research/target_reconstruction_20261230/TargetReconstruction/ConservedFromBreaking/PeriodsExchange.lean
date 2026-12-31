import TargetReconstruction.Statements.ConservedFromBreaking
import TargetReconstruction.Periodic.WordNLabels
import TargetReconstruction.TargetLabels.Wightman

/-! Conservation at any position of a word on the torus. -/

namespace TargetReconstruction.WardPeriods
open Paper Periodic Periodic.WordN
open scoped SchwartzMap LineDeriv
noncomputable section

variable {V : Type} [AddCommGroup V] [Module ℂ V] {o : Ops V}
  {o' : Ops (Field → ℂ)} {j : (Field → ℂ) →ₗ[ℂ] V}

theorem flow_odd (h : TargetLabels o o' j) (z y : ℂ) (α μ : Fin 4) :
    o.par (flow j z y α μ) = -flow j z y α μ := by
  have he (a : Field → ℂ) : o.par (j a) = j (o'.par a) := (h.rot _ a).symm
  have ho (ρ σ s : Fin 4) : o'.par (unit (.strength ρ σ s)) = -unit (.strength ρ σ s) :=
    par_strength h.target ρ σ s
  rw [flow, map_smul, he]
  simp only [current, map_sum, map_smul, ho, smul_neg, Finset.sum_neg_distrib, map_neg]

abbrev axis (μ : Fin 4) : Space := EuclideanSpace.single μ 1

variable {p : ℕ → ℝ} {S : ℕ → Word V → ℂ} {m : ℕ} {δ : ℝ} {J : Fin 4 → V}

theorem at_slot (h : PeriodicLaws o p S) (odd : ∀ μ, o.par (J μ) = -J μ)
    (hc : ConservedAt (p m) (S m) J) (hd : 0 < δ)
    (u w : Word V) (f : Test) (hw : Nice (p m) δ (u ++ (0,f) :: w)) :
    ∑ μ, S m (u ++ (J μ, ∂_{axis μ} f) :: w) = 0 := by
  induction w generalizing u with
  | nil =>
    apply hc u f (sep hd hw)
    intro x hx μ
    exact (hw.inside (0,f) (by simp) x hx μ).trans_lt (sub_lt_self _ hd)
  | cons e w ih =>
    rcases e with ⟨v,g⟩
    have swapped (a : V) : Nice (p m) δ (u ++ (a,g) :: (0,f) :: w) :=
      nice_slot (nice_perm hw ((List.Perm.swap (v,g) (0,f) w).append_left u)) Set.Subset.rfl
    have right (a : V) (μ : Fin 4) :
        Nice (p m) δ (u ++ (a,g) :: (J μ, ∂_{axis μ} f) :: w) := by
      have hs : Nice (p m) δ ((u ++ [(a,g)]) ++ (0,f) :: w) := by simpa using swapped a
      simpa using nice_slot (b := (J μ, ∂_{axis μ} f)) hs
        (SchwartzMap.tsupport_lineDerivOp_subset _ _)
    have zero (a : V) : ∑ μ, S m (u ++ (a,g) :: (J μ, ∂_{axis μ} f) :: w) = 0 := by
      simpa using ih (u ++ [(a,g)]) (by simpa using swapped a)
    have step (a : V) (ha : Homog o a) :
        ∑ μ, S m (u ++ (J μ, ∂_{axis μ} f) :: (a,g) :: w) = 0 := by
      rcases ha with he | he
      · refine (Finset.sum_congr rfl fun μ _ => ?_).trans (zero a)
        exact h.even m u w _ _ (sep hd (right a μ)) he
      · refine (Finset.sum_congr rfl fun μ _ => ?_).trans
          ((Finset.sum_neg_distrib (fun μ => S m (u ++ (a,g) :: (J μ, ∂_{axis μ} f) :: w))).trans (by rw [zero a, neg_zero]))
        exact h.odd m u w _ _ (sep hd (right a μ)) he (odd μ)
    have splitLabel (μ : Fin 4) :
        S m (u ++ (J μ, ∂_{axis μ} f) :: (v,g) :: w) =
          S m (u ++ (J μ, ∂_{axis μ} f) :: (part o false v,g) :: w) +
          S m (u ++ (J μ, ∂_{axis μ} f) :: (part o true v,g) :: w) := by
      let e := (J μ, ∂_{axis μ} f)
      have hs : Separate (p m) ((u ++ [e]) ++ (v,g) :: w) := by
        simpa [e] using sep hd (nice_slot (b := e) hw
          (SchwartzMap.tsupport_lineDerivOp_subset _ _))
      have eq := h.linear_label m (u ++ [e]) w 1 (part o false v) (part o true v) g (sep_label hs)
      simpa [e, parts] using eq
    simp_rw [splitLabel]
    rw [Finset.sum_add_distrib, step _ (homog_part o false v), step _ (homog_part o true v), add_zero]

end
end TargetReconstruction.WardPeriods
