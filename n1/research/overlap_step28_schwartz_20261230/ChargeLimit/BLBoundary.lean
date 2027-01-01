import ChargeLimit.BLCross

/-! The normal jump adds a nonnegative boundary square to the differentiated form. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Grid

variable {I Ω : Type} {G : Grid I Ω} {i j : I} {x y : Ω} {f g u : Ω → ℝ}
variable {a : I → Ω → ℝ} {w : Ω → ℝ}

def boundary (G : Grid I Ω) (i : I) (x : Ω) : ℝ :=
  if G.live i ((G.step i).symm x) then 0 else 1

lemma boundary_nonneg (G : Grid I Ω) (i : I) (x : Ω) : 0 ≤ G.boundary i x := by
  unfold boundary
  split <;> simp

lemma normal (h : G.live i x) (a : I → Ω → ℝ) (u : Ω → ℝ) :
    G.D i (G.part a i u) x =
      G.part (G.shifted a i) i (G.D i u) x + G.curvature a x i i * G.D i u x +
        G.boundary i x * G.D i u x := by
  rw [D,if_pos h]
  simp only [part,shifted,curvature,D,boundary,Equiv.symm_apply_apply,Equiv.apply_symm_apply,if_pos h]
  split_ifs <;> ring

theorem commute_D [Fintype I] (h : G.live i x) (a : I → Ω → ℝ) (u : Ω → ℝ) :
    G.D i (G.generator a u) x =
      G.generator (G.shifted a i) (G.D i u) x +
      ∑ j, G.curvature a x i j * G.D j u x + G.boundary i x * G.D i u x := by
  have he (j) : G.D i (G.part a j u) x =
      G.part (G.shifted a i) j (G.D i u) x + G.curvature a x i j * G.D j u x +
        if j = i then G.boundary i x * G.D i u x else 0 := by
    by_cases hj : j = i
    · subst j
      rw [if_pos rfl,normal h]
    rw [if_neg hj,add_zero,cross h (Ne.symm hj)]
  have hs := Finset.sum_congr (s₁:=Finset.univ) rfl (fun j _ => he j)
  simp only [Finset.sum_add_distrib,Finset.sum_ite_eq',Finset.mem_univ,if_true] at hs
  rw [D,if_pos h]
  simp only [D,if_pos h,Finset.sum_sub_distrib] at hs
  simp only [D,if_pos h]
  exact hs

end ChargeLimit.Brascamp.Grid
