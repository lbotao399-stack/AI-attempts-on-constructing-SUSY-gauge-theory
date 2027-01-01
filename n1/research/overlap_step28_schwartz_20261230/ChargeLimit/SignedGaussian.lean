import ChargeLimit.IntegratedRows

/-! Weak continuity of the entire finite Grassmann exponential along the actual coarse path. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Thermal

open Laplace (action prefactor mean partition heat rate Vanishes)
open TreeHaar (Free fill)
open Haar (law)
variable {N : ℕ+} {c : SU2 → ℝ} {s t β ε κ : ℝ}

namespace Signed
open Equation (Mark)
open Model (Smooth averageC)
open Tree (Tangent)
variable {P : ℝ → GaugeField N} {A : Tree.Links N} {V : GaugeField N}

def Weak (Y : ℝ → Grassmann N) := ∀ φ : Grassmann N →ₗ[ℂ] ℂ, ContinuousAt (fun t => φ (Y t)) 0

variable {Y Z : ℝ → Grassmann N}

lemma Weak.const (A : Grassmann N) : Weak (fun _ => A) := fun _ => continuousAt_const

lemma Weak.mul (hy : Weak Y) (hz : Weak Z) : Weak (fun t => Y t * Z t) := by
  intro φ
  let b := Module.finBasis ℂ (Grassmann N)
  have h (t : ℝ) : φ (Y t * Z t) = ∑ i, b.coord i (Y t) * φ (b i * Z t) :=
    Tame.expand Y (φ.comp (LinearMap.mulRight ℂ (Z t))) t
  simp only [h]
  exact tendsto_finsetSum _ fun i _ => (hy (b.coord i)).mul
    (hz (φ.comp (LinearMap.mulLeft ℂ (b i))))

lemma Weak.pow (hy : Weak Y) (k : ℕ) : Weak (fun t => Y t ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact Weak.const _
  | succ k ih =>
    simp only [pow_succ]
    exact ih.mul hy

lemma Weak.form {M : ℝ → FieldOp N} (hm : ContinuousAt M 0) :
    Weak (fun t => Paper.form (M t)) := by
  intro φ
  have he (i j) := ((continuous_id (X:=FieldOp N)).matrix_elem i j).continuousAt.comp hm
  simp only [Paper.form,map_sum,map_smul,smul_eq_mul]
  exact continuousAt_const.mul (tendsto_finsetSum _ fun p _ =>
    tendsto_finsetSum _ fun q _ => (he p q).tendsto.mul tendsto_const_nhds)

lemma Weak.gaussian {M : ℝ → FieldOp N} (hm : ContinuousAt M 0) :
    Weak (fun t => gaussianOn (M t)) := by
  intro φ
  simp only [gaussianOn,map_sum,map_smul,smul_eq_mul]
  exact tendsto_finsetSum _ fun k _ =>
    tendsto_const_nhds.mul (((Weak.form hm).pow k) φ)

theorem gaussian (hc : IsCutoff c) (k : Tangent P A) :
    Weak (fun t => Push.G (opposite N) (P t)) := by
  have ht := (Model.velocity k).operator hc
  simp only [Center.operator,Model.path,TreeHaar.product] at ht
  exact Weak.gaussian (M:=fun t => onSpin chargeConj * overlap (opposite N) (P t))
    (continuousAt_const.mul ht)

end Signed

end ChargeLimit.Thermal
