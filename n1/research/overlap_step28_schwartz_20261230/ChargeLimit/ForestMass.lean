import ChargeLimit.ForestTotal

/-! Control of all link lengths from the anchored products and the curvature, including the trivial fiber. -/
noncomputable section
open Paper
namespace ChargeLimit.Forest
open Whitney (Bit root node lo hi lo_self hi_self lo_ne hi_ne)
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {b d : Bit}

variable {G : Type} [Group G]
variable {U V : Links (N*2) G} {t s : Paper.Lattice (N*2) → G}

variable {L : G → ℝ}

def linkSq (L : G → ℝ) (U : Links N G) :=
  ∑ i, ∑ x : Lattice N, L (U (x,i)) ^ 2

omit [Group G] in
lemma link_pos (L : G → ℝ) (U : Links N G) : 0 ≤ linkSq L U :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma flat (L : G → ℝ) (hc : coarse U = 1) :
    distanceSq L U = linkSq L U := by
  unfold distanceSq linkSq
  simp only [Whitney.sum (N:=N),residual,hc,reference,Pi.one_apply,ite_self,inv_one,mul_one]

lemma Length.reference_sq (h : Length L) (V : Links N G) (x : Lattice N) (i : Fin 4) :
    ∑ b, L (reference V x b i) ^ 2 = 8 * L (V (x,i)) ^ 2 := by
  have he (b : Bit) : L (reference V x b i) ^ 2 = hit b i * L (V (x,i)) ^ 2 := by
    cases hb : b i <;> simp [reference,hit,hb,h.unit]
  simp only [he,← Finset.sum_mul,eight]

lemma Length.component (h : Length L) (u v : G) :
    L u ^ 2 ≤ 2 * L (u*v⁻¹) ^ 2 + 2 * L v ^ 2 := by
  have he := h.mul (u*v⁻¹) v
  rw [inv_mul_cancel_right] at he
  nlinarith [pow_le_pow_left₀ (h.nonneg _) he 2,sq_nonneg (L (u*v⁻¹) - L v)]

theorem Length.links (h : Length L) (U : Links (N*2) G) :
    linkSq L U ≤ 2 * distanceSq L U + 16 * linkSq L (coarse U) := by
  unfold linkSq distanceSq
  simp only [Whitney.sum (N:=N),Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x _ => ?_
  rw [show 16 * L (coarse U (x,i)) ^ 2 =
      2 * ∑ b, L (reference (coarse U) x b i) ^ 2 by rw [h.reference_sq]; ring,
    Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun b _ => h.component _ _

theorem Length.fiber (h : Length L) (hf : Fixed U) (hc : coarse U = 1) :
    linkSq L U ≤ 32 * curvatureSq L U := by
  rw [← flat L hc]
  exact h.global_bound hf

theorem Length.all (h : Length L) (hf : Fixed U) :
    linkSq L U ≤ 64 * curvatureSq L U + 16 * linkSq L (coarse U) := by
  linarith [h.links U,h.global_bound hf]

end ChargeLimit.Forest
