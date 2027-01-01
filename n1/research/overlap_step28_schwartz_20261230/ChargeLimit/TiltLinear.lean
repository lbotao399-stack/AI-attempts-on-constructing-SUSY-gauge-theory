import ChargeLimit.NeumannProduct

/-! Linear tilts preserve the Hessian. The Poincaré input therefore remains uniform in the tilt. -/
noncomputable section
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Brascamp.Mesh

variable {I : Type} {n : ℕ+} {r h κ : ℝ}
variable {k l : Key I n} {x y : Space I} {i j : I}
variable [Fintype I] {F G : ℝ → Space I → ℝ} {f g : Space I → ℝ}
variable {V : Space I → ℝ} {m : I → ℝ} {v : Space I}
variable {L : Space I →L[ℝ] ℝ} {t a b : ℝ}

def tilt (V : Space I → ℝ) (L : Space I →L[ℝ] ℝ) (t : ℝ) (x : Space I) := V x - t * L x

lemma Potential.tilted (hd : Potential r V) (L : Space I →L[ℝ] ℝ) (t : ℝ) :
    Potential r (tilt V L t) :=
  fun x hx => (hd x hx).sub (contDiffAt_const.mul L.contDiff.contDiffAt)

lemma hess_tilt (hx : ContDiffAt ℝ 2 V x) (L : Space I →L[ℝ] ℝ) (t : ℝ) :
    hess (tilt V L t) x = hess V x := by
  have he : fderiv ℝ (tilt V L t) =ᶠ[𝓝 x] (fun z => fderiv ℝ V z - t • L) := by
    filter_upwards [hx.eventually (by simp)] with z hz
    exact (((hz.differentiableAt (by norm_num)).hasFDerivAt).sub
      (L.hasFDerivAt.const_mul t)).fderiv
  unfold hess
  rw [he.fderiv_eq]
  exact (((hx.fderiv_right (m:=1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt.sub_const
    (t • L)).fderiv

lemma Lower.tilted (hs : Lower r κ m V) (hd : Potential r V) (L : Space I →L[ℝ] ℝ) (t : ℝ) :
    Lower r κ m (tilt V L t) := by
  intro x hx v
  rw [hess_tilt (hd x hx)]
  exact hs _ hx v

def varianceScale (L : Space I →L[ℝ] ℝ) := ∑ i, (L (axis i))^2

lemma linear_cost (L : Space I →L[ℝ] ℝ) : cost (fun _ => 1) L = fun _ => varianceScale L := by
  funext x
  simp [cost,partialAt,L.hasFDerivAt.fderiv,varianceScale]

end ChargeLimit.Brascamp.Mesh
