import ChargeLimit.WardCarrier

/-! A reflected two-point reading on the Euclidean side. It is
positive on every Wightman realization, before any integration
over sectors. The reflection includes the full label matrix. -/
noncomputable section
open Paper Filter Set MeasureTheory Complex
open scoped SchwartzMap Topology ContDiff InnerProductSpace
namespace ChargeLimit.LatticeWard
open Ordered
open Physical (partialTest)
variable {T : QuantumTheory} {L : Regulators} {k : ℕ}
open Physical (kin vacuum divCurrent partial_eq partial_compact TestFamily conserved)
open Tubes
variable {D : Data} {a b : Paper.Field} {f g : Test} {z y : ℂ} {α : Fin 4} {t : ℝ}

def score (D : Data) (z y : ℂ) (α : Fin 4) (t : ℝ) (g : Test) :=
  ∑ ν, ∑ d, star (mark z y ν α d) * ∑ a, conjugation d a *
    mixed D z y α a (across t (partialTest g ν)) g

lemma left_expand (W : IsWightman T) (z y : ℂ) (α : Fin 4) (t : ℝ) (n : ℕ)
    (hg : HasCompactSupport (⇑g)) (v : T.domain) :
    ⟪(currentVector W z y α t n hg : T.H),(v:T.H)⟫_ℂ =
      ∑ ν, ∑ d, star (mark z y ν α d) * ∑ a, conjugation d a *
        ⟪T.vacuum,(T.field a (wave t n (across_compact t (partial_compact hg ν))) v:T.H)⟫_ℂ := by
  have he (d : Paper.Field) (q : Test) :
      ⟪(T.field d q (vacuum (kin W)):T.H),(v:T.H)⟫_ℂ =
        ∑ a, conjugation d a * ⟪T.vacuum,(T.field a (mirror q) v:T.H)⟫_ℂ := by
    rw [(Physical.field_adj (kin W) d q).symm]
    simp only [Physical.dagger,LinearMap.sum_apply,LinearMap.smul_apply,
      Submodule.coe_sum,Submodule.coe_smul,inner_sum,inner_smul_right,Physical.vacuum]
  simp only [currentVector,carrier_expand W,LinearMap.sum_apply,LinearMap.smul_apply,
    Submodule.coe_sum,Submodule.coe_smul,sum_inner,inner_smul_left,he]
  refine Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun d _ => ?_
  rw [wave_across t (partial_compact hg ν) n]
  rfl

theorem score_limit (W : IsWightman T) (z y : ℂ) (α : Fin 4) (hg : Early t g) :
    Tendsto (fun n => ⟪(currentVector W z y α t n hg.1 : T.H),
      (currentVector W z y α t n hg.1 : T.H)⟫_ℂ) atTop
      (𝓝 (score (sector T) z y α t g)) := by
  simp only [left_expand,score]
  exact tendsto_finsetSum _ fun ν _ => tendsto_finsetSum _ fun d _ =>
    (tendsto_finsetSum _ fun a _ =>
      (mixed_limit W z y α a (hg.diff ν).across hg).const_mul (conjugation d a)).const_mul _

lemma hilbert_square (T : QuantumTheory) (v : T.H) :
    (⟪v,v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜:=ℂ) _

theorem score_nonneg (W : IsWightman T) (z y : ℂ) (α : Fin 4) (hg : Early t g) :
    0 ≤ (score (sector T) z y α t g).re := by
  apply le_of_tendsto_of_tendsto' tendsto_const_nhds
    (Complex.continuous_re.continuousAt.tendsto.comp (score_limit W z y α hg))
  intro n
  rw [Function.comp_apply,hilbert_square T]
  exact sq_nonneg _

theorem score_zero (W : IsWightman T) (hc : conserved T z y) (α : Fin 4) (hg : Early t g) :
    score (sector T) z y α t g = 0 := by
  unfold score
  refine Finset.sum_eq_zero fun ν _ => Finset.sum_eq_zero fun d _ => ?_
  simp only [mixed_zero W hc α _ (hg.diff ν).across hg,mul_zero,Finset.sum_const_zero]

end ChargeLimit.LatticeWard
