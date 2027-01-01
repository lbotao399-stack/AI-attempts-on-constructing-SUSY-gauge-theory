import ChargeLimit.GRPair

/-! Polarization on the real Cartan slice with generator minus one half of the unhalved color generator. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.RealWave

open Matrix
open FiniteDet
variable {i j : Fin 4} {h m t : ℝ} {d : ℤ} {c : Root} {N : ℕ+}
variable {f : Pair → ℂ} {u v p : Pair}

def e₁ : Pair := (1,0)
def e₂ : Pair := (0,1)
def cosine : Pair := (-1/4:ℂ) • e₁ + (-1/4:ℂ) • e₂
def sine : Pair := (-Complex.I/4) • e₁ + (Complex.I/4) • e₂
def restrict (f : Pair → ℂ) (x y : ℝ) := (f (x,y)).re

lemma mixed_eq (hf : ContDiffAt ℂ 2 f 0) :
    FiniteDet.mixed (restrict f) = (second f e₁ e₂).re := by
  refine ((both hf e₁ e₂).congr_of_eventuallyEq ?_).deriv
  filter_upwards [close hf e₁] with x hx
  have he : (fun y : ℝ => ((x:ℂ),(y:ℂ))) = fun y : ℝ => x • e₁ + y • e₂ := by
    funext y
    simp [e₁,e₂,Complex.real_smul]
  have h : HasDerivAt (fun y : ℝ => ((x:ℂ),(y:ℂ))) e₂ 0 := by
    rw [he]
    exact (travel e₂ 0).const_add _
  rw [show x • e₁ = ((x:ℂ),((0:ℝ):ℂ)) by simp [e₁,Complex.real_smul]] at hx ⊢
  exact (along h hx).deriv

lemma contract (hf : ContDiffAt ℂ 2 f 0) :
    second f cosine cosine + second f sine sine = second f e₁ e₂ / 4 := by
  have h : second f e₂ e₁ = second f e₁ e₂ :=
    (hf.isSymmSndFDerivAt (by simp)).eq e₂ e₁
  simp only [cosine,sine,map_add,map_smul,_root_.add_apply,
    _root_.smul_apply,smul_eq_mul,h]
  ring_nf
  simp only [Complex.I_sq]
  ring

theorem polarize (hf : ContDiffAt ℂ 2 f 0) :
    Screening.quad (line f cosine) + Screening.quad (line f sine) = FiniteDet.mixed (restrict f) / 8 := by
  have h := congrArg Complex.re (contract hf)
  rw [Complex.add_re,show (4:ℂ) = ((4:ℝ):ℂ) by norm_num,Complex.div_ofReal_re] at h
  rw [Screening.quad,Screening.quad,smul_eq_mul,smul_eq_mul,line_second hf,line_second hf,mixed_eq hf]
  linarith

end ChargeLimit.VectorLoop.RealWave
