import TargetBareSeeds.Star
import TargetBareSeeds.Rectangle

/-! One call of the original whole-word comparison serves every entry of a finite family, including lists of different lengths. -/

namespace TargetBareSeeds
noncomputable section
open Matrix Paper TargetReconstruction Filter Topology
open TargetProductBridge TargetReconstruction.Bounds
open scoped SchwartzMap
open TargetBareTransport
open TargetBareDifferences (D code family family_path family_reference Seeds)
open TargetBareClover (mixtures reference)
variable {p : ℕ → ℝ} {N : ℕ → ℕ → ℕ+} {Z : ℕ → ℕ → Matrix Field Field ℂ}
  {X Y : RawArray p N Z} {ι : Bare →ₗ[ℂ] X.R} {κ : Bare →ₗ[ℂ] Y.R}
  {c : SU2 → ℝ} {β : ℕ → ℕ → ℝ} {F : Seeds}
variable (h : IsBare X (mixtures F) ι) (k : IsBare Y (family p N F) κ)
open TargetBareDifferences (Axis Path)
variable {m : ℕ} {u w : Word Y.R} {f : Test}
open scoped ComplexConjugate

def placed {V : Type} (d : ℝ) (w : Word V) := Separate d w ∧ InHalf d w

theorem placed_lift {V W : Type} (S : W → List (Term V)) {d : ℝ} {w : Word W}
    (b : placed d w) (i : Fin (liftWord S w).length) : placed d ((liftWord S w).get i) :=
  have v := lift_inside (List.get_mem _ i)
  ⟨v.sep b.1, v.half b.2⟩

theorem batch {I : Type} [Fintype I] (P : X.WordComparison c β m)
    (a : I → Word X.R) (ha : ∀ i, placed (p m) (a i)) {ε : ℝ} (he : 0 < ε) :
    ∃ t, ∀ᶠ n in atTop, 0 ≤ P.u t n ∧ (∀ i, InPast (P.W t n (a i))) ∧
      ∀ θ, IsMirror θ → ∀ i j,
        ‖X.value c β m n (starred X (a i) ++ a j) -
          bracket (P.β' t n) c (P.u t n) (P.M t n) θ (P.W t n (a i)) (P.W t n (a j))‖ ≤ ε := by
  let f := Fintype.equivFin I
  obtain ⟨t,z⟩ := P.close (Fintype.card I) (a ∘ f.symm)
    (fun i => starred X (a (f.symm i))) (fun i => ha (f.symm i))
    (fun i => reflected_word X _) ε he
  refine ⟨t, ?_⟩
  filter_upwards [z] with n h
  refine ⟨h.1,fun i => ?_,fun θ hθ i j => ?_⟩
  · simpa only [Function.comp_apply,Equiv.symm_apply_apply] using h.2.1 (f i)
  · simpa only [bracket,Function.comp_apply,Equiv.symm_apply_apply]
      using h.2.2 θ hθ (f i) (f j)

theorem finite_error {a b : ℕ} {δ : ℝ} (F G : Fin a → Fin b → ℂ)
    (h : ∀ i j, ‖F i j - G i j‖ ≤ δ) :
    ‖(∑ i, ∑ j, F i j) - ∑ i, ∑ j, G i j‖ ≤ a * (b * δ) := by
  simp only [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have z := Finset.sum_le_sum (s := Finset.univ) fun (i : Fin a) _ =>
    (norm_sum_le Finset.univ (fun j => F i j - G i j)).trans
      (Finset.sum_le_sum fun j _ => h i j)
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using z

theorem tolerance {ε : ℝ} (he : 0 < ε) (a : ℕ) :
    ∃ δ > 0, ∀ i j : ℕ, i ≤ a → j ≤ a → (i : ℝ) * (j * δ) ≤ ε / 2 := by
  let δ := (ε / 2) / ((a : ℝ) * a + 1)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ,hd,fun i j hi hj => ?_⟩
  rw [← mul_assoc]
  have z : (i : ℝ) * j ≤ (a : ℝ) * a + 1 := by
    have k : (i : ℝ) * j ≤ (a : ℝ) * a := by exact_mod_cast Nat.mul_le_mul hi hj
    exact k.trans (by simp)
  exact (mul_le_mul_of_nonneg_right z hd.le).trans_eq
    (mul_div_cancel₀ _ (by positivity))

end
end TargetBareSeeds

#print axioms TargetBareSeeds.placed
#print axioms TargetBareSeeds.placed_lift
#print axioms TargetBareSeeds.batch
#print axioms TargetBareSeeds.finite_error
#print axioms TargetBareSeeds.tolerance
