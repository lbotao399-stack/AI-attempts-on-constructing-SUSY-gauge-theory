import Recon.Proof.ProductTools

/-!
# Induction on the first factor of `ope`, and the smooth dependence on the point

* `ope_ind`: induction on products of letters from the left; at an anticommuting letter one also has the hypothesis for `par A`, as `ope_od` needs it.
* `sm_cE`, `sm_cO`, `sm_ope`: contractions and free products are finite sums with smooth coefficients (`Sm`).
-/

noncomputable section

open Complex Matrix GoT.WardLib LatticeDag.RingSplit LatticeDag.RingSplit.FreeModel

namespace Recon.Free

/-- Induction for the first factor of `ope`. -/
theorem ope_ind {C : Alg → Prop} (c : ∀ r : ℂ, C (algebraMap ℂ _ r)) (m : ∀ (r : ℂ) x, C x → C (r • x)) (e : ∀ l A, C A → C (ev l * A))
    (o : ∀ l A, C A → C (par A) → C (od l * A)) (a : ∀ x y, C x → C y → C (x + y)) (x) : C x := by
  have : ∀ σ : ℂ, C (sg σ x) := by
    refine indl (C := fun x => ∀ σ : ℂ, C (sg σ x)) (fun r σ => ?_) (fun r x hx σ => ?_) (fun u x hx σ => ?_)
      (fun w x hx σ => ?_) (fun x y hx hy σ => ?_) x
    · rw [AlgHom.commutes]; exact c r
    · rw [map_smul]; exact m r _ (hx σ)
    · rw [map_mul, sg_ev]; exact e _ _ (hx σ)
    · rw [map_mul, sg_od, smul_mul_assoc]; exact m σ _ (o _ _ (hx σ) (by rw [par_eq, sg_sg]; exact hx _))
    · rw [map_add]; exact a _ _ (hx σ) (hy σ)
  simpa using this 1

theorem sm_num {f : E4 → ℂ} (h : ContDiffOn ℝ (⊤ : ℕ∞) f {0}ᶜ) : Sm fun u => algebraMap ℂ Alg (f u) := by
  simpa only [Algebra.algebraMap_eq_smul_one] using Sm.smul f (1 : Alg) h

theorem sm_cE (l : Lett) (V : Alg) : Sm fun u => cE u l V := by
  refine ind (C := fun V => Sm fun u => cE u l V) (fun r => ?_) (fun l' => ?_) (fun l' => ?_) (fun x y hx hy => ?_) (fun x y hx hy => ?_)
    V <;> beta_reduce at *
  · simp only [cE_c]; exact .const 0
  · simp only [cE_ev, LinearMap.neg_apply]; exact sm_num (pair_smooth' _ _ _).neg
  · simp only [cE_od]; exact .const 0
  · simp only [cE_mul]; exact .add _ _ ((Sm.const x).mul hy) (hx.mul (.const y))
  · simp only [map_add]; exact .add _ _ hx hy
theorem sm_cO (l : Lett) (V : Alg) : Sm fun u => cO u l V := by
  refine ind (C := fun V => Sm fun u => cO u l V) (fun r => ?_) (fun l' => ?_) (fun l' => ?_) (fun x y hx hy => ?_) (fun x y hx hy => ?_)
    V <;> beta_reduce at *
  · simp only [cO_c]; exact .const 0
  · simp only [cO_ev]; exact .const 0
  · simp only [cO_od]; exact sm_num (pair_smooth' _ _ _)
  · simp only [cO_mul]; exact .add _ _ ((Sm.const (par x)).mul hy) (hx.mul (.const y))
  · simp only [map_add]; exact .add _ _ hx hy

/-- A letter times a polynomial, as a linear map of the polynomial. -/
def tm (l : Lett) : Spin →ₗ[ℂ] Lett where
  toFun t c := (t * (l c).1, t * (l c).2)
  map_add' s t := by funext c; simp [add_mul]
  map_smul' r t := by funext c; simp
theorem tl_eq (n u l) : tl n u l = tm l (tay n u) := rfl

/-- **The free product depends smoothly on the point**, as a finite sum. -/
theorem sm_ope (n : ℕ) (A : Alg) : ∀ V, Sm fun u => ope n u A V := by
  refine ope_ind (C := fun A => ∀ V, Sm fun u => ope n u A V) (fun r V => ?_) (fun r A hA V => ?_) (fun l A hA V => ?_) (fun l A hA hA' V => ?_)
    (fun x y hx hy V => ?_) A
  · simp only [ope_c]; exact .const _
  · simp only [map_smul, LinearMap.smul_apply]; exact (hA V).map (r • .id)
  · simp only [ope_ev, tl_eq]
    exact .add _ _ (((sm_tay n).map (ev ∘ₗ tm l)).mul (hA V)) ((sm_cE l V).app (T := fun u => ope n u A) hA)
  · simp only [ope_od, tl_eq]
    exact .add _ _ (((sm_tay n).map (od ∘ₗ tm l)).mul (hA V)) ((sm_cO l V).app (T := fun u => ope n u (par A)) hA')
  · simp only [map_add, LinearMap.add_apply]; exact .add _ _ (hx V) (hy V)

end Recon.Free
