import ChargeLimit.ProbePath

/-! Averaging four global colour rotations cancels the full first variation. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Laplace.Probe

open scoped ContDiff
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {f g : E → ℝ} {x : E} {A B K L : ℝ}


abbrev Spins := Option (Fin 3)

def mean (v : Spins → ℝ) := (∑ i, v i) / 4

structure Turns (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  act : Spins → E →ₗ[ℝ] E
  cancel : ∀ x, ∑ i, act i x = 0
  small : ∀ i x, ‖act i x‖ ≤ ‖x‖

variable {X W : E} {D t : ℝ}

lemma mean_bound {v : Spins → ℝ} (h : ∀ i, |v i| ≤ A) : |mean v| ≤ A := by
  rw [mean,abs_div,abs_of_pos (show 0 < (4:ℝ) by norm_num)]
  exact (div_le_iff₀ (by norm_num : 0 < (4:ℝ))).mpr
    ((Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)).trans_eq (by
        rw [Finset.sum_const,Finset.card_univ,show Fintype.card Spins = 4 by decide]
        simp [mul_comm])))

def Turns.avg (T : Turns E) (f : E → ℝ) (X : E) := mean (fun i => f (T.act i X))
def Turns.q (T : Turns E) (f : E → ℝ) (W : E) :=
  mean (fun i => Chart.diag f 0 (T.act i W) / 2)

lemma Turns.quad (T : Turns E) (h : Jet f 0 A K) (hw : ‖W‖ ≤ D) :
    |T.q f W| ≤ A*K^2*D^2 := by
  apply mean_bound
  intro i
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ)<2)]
  have hi := (T.small i W).trans hw
  exact (div_le_self (abs_nonneg _) (by norm_num)).trans
    ((h.hess hi hi).trans_eq (by ring))

lemma Turns.taylor (T : Turns E) (hu : Tangent X W D t) (hK : 1 ≤ K)
    (h : ∀ z, ‖z‖ ≤ |t| * D → Jet f z A K) :
    |T.avg f X - f 0 - t^2 * T.q f W| ≤ 2*A*K^3*(|t| * D)^3 := by
  have ha (i : Spins) : Tangent (T.act i X) (T.act i W) D t := by
    refine ⟨(T.small i _).trans hu.x, (T.small i _).trans hu.w, ?_⟩
    simpa only [map_sub,map_smul] using (T.small i _).trans hu.rem
  have he := mean_bound fun i => Jet.curve (ha i) hK h
  simp only [mean, Finset.sum_sub_distrib, Finset.sum_const,Finset.card_univ,
    show Fintype.card Spins = 4 by decide, ← Finset.mul_sum,← map_sum,T.cancel,map_zero] at he
  unfold avg q mean
  convert he using 2
  simp only [nsmul_eq_mul,Nat.cast_ofNat]
  ring

end ChargeLimit.Laplace.Probe
