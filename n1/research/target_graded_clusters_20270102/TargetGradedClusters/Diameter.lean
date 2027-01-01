import TargetGradedClusters.Sector

/-! A common bound across the large- and small-diameter regions. The transition radius may be enlarged before the readings are tested. -/

namespace TargetGradedClusters
noncomputable section
open Finset
variable {J : Type*} [LinearOrder J]
variable (p : J → Bool)
variable {w : J → ℝ} {K L : ℝ} {F G : Table J}
variable [Fintype J]
open TargetEnclosingTest Filter Topology GoT
def prefactor (J : Type*) [Fintype J] (B K L D : ℝ) (M : ℕ) :=
  max ((1 + D)^M * passive J K)
    ((2 * |aspect J|)^M * constantLog J K * (B*L / M))

theorem prefactor_nonneg (J : Type*) [Fintype J] (B K L : ℝ) {D : ℝ} (d : 1 ≤ D) (M : ℕ) :
    0 ≤ prefactor J B K L D M :=
  le_max_of_le_left (mul_nonneg (pow_nonneg (by linarith) _) (passive_nonneg J K))

omit [LinearOrder J] in
theorem scale_out {g R D B y W : ℝ} (M : ℕ) (q : 0 < g) (r : 1 ≤ R)
    (t : R = g * aspect J) (b : 0 ≤ B) (l : 0 ≤ L) (w : 0 ≤ W)
    (h : y ≤ constantLog J K * (B*L / M / g^M) * W) :
    (1+R)^M * y ≤ prefactor J B K L D M * W := by
  have e : 1+R ≤ (2 * |aspect J|) * g := by
    nlinarith [mul_le_mul_of_nonneg_right (le_abs_self (aspect J)) q.le]
  have n := cost_log J K
  refine le_trans (mul_le_mul_of_nonneg_left h (pow_nonneg (by linarith) _)) ?_
  refine le_trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by linarith) e M) (by positivity)) ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) w)
  rw [mul_pow]
  exact le_of_eq (by field_simp)

theorem all_diameters (J : Type*) [LinearOrder J] [Fintype J] :
    ∃ c B : ℝ, 0 < c ∧ c ≤ 1/16 ∧ 0 ≤ B ∧
      ∀ (x : J → E4) (R D : ℝ), (R = 0 ∨ Diameter x R) → 1 ≤ D →
        ∃ (a : Fin 4) (A : Finset J),
          (D ≤ R → Split x (R / aspect J) a A) ∧
          ∀ (p : J → Bool) (F : Table J) (w : J → ℝ) (K L : ℝ) (M : ℕ),
            (∀ i, 0 ≤ w i) → 0 ≤ L → 0 < M → F ∅ = 1 → Pure p F → Bound w K F →
            (D ≤ R → Readings p x a A (R / aspect J) c M L w F) →
            (1+R)^M * ‖connected p F univ‖ ≤ prefactor J B K L D M * ∏ i, w i := by
  obtain ⟨c,B,d,u,b,z⟩ := translate J
  refine ⟨c,B,d,u,b,?_⟩
  intro x R D e o
  by_cases h : D ≤ R
  · have l := o.trans h
    have a0 : Diameter x R := e.resolve_left (by linarith)
    obtain ⟨a,A,g,t,q,r,m⟩ := z x R a0
    have y : R = g * aspect J := (div_eq_iff (show aspect J ≠ 0 by
      intro v; rw [v,_root_.div_zero] at q; linarith)).mp q.symm
    subst g
    refine ⟨a,A,fun _ => r,?_⟩
    intro p F w K L M k v n f i l' z'
    exact scale_out M t l y b v (prod_nonneg fun j _ => k j)
      (m p F w K L M k v n f i l' (z' h))
  refine ⟨0,∅,fun a => False.elim (h a),?_⟩
  intro p F w K L M k _ _ f _ l _
  have y : 0 ≤ R := e.elim (fun r => r.ge) fun r => r.1.le
  have a := bounded p k f l univ
  refine (mul_le_mul (pow_le_pow_left₀ (by linarith) (by linarith : 1+R ≤ 1+D) M)
    a (norm_nonneg _) (pow_nonneg (by linarith) _)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_left _ _) (prod_nonneg fun j _ => k j)

end
end TargetGradedClusters

#print axioms TargetGradedClusters.prefactor
#print axioms TargetGradedClusters.prefactor_nonneg
#print axioms TargetGradedClusters.scale_out
#print axioms TargetGradedClusters.all_diameters
