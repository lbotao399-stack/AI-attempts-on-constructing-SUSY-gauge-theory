import Paper.Flow
import YM.Extra.WILSON_STARTUP.Funds
import YM.Extra.WILSON_STARTUP.Labels
import YM.CF.Reef.Aqua

noncomputable section
namespace YM.CF.Py.Rate
open Function Filter Metric Lattice Wilson Laurent Finset MeasureTheory RG Precision Tree
open Skye Scree
open scoped Topology ContDiff BigOperators Classical ComplexConjugate
open Cube SU Fock Lat Rush Paige Spire
open Ione
open YM.WilsonStartup

namespace SmoothScalarTop
variable {n : Side} (p : BudgetPoint) (clip : RG.Clip)
variable (cStar fStar : SU.E → ℝ)

/-- A real smooth trace extension: the identity-neighborhood logarithm times a
fixed cutoff supported strictly before its possible pole. -/
def logWindow (r s : ℝ) : ℝ :=
  expNegInvGlue (r/2-s) / (expNegInvGlue (r/2-s)+expNegInvGlue (s-r/4))
def traceLog (r s : ℝ) : ℝ :=
  -(logWindow r s) * s^2/(r^2*(r-s))

/-- Actual signed physical face -> native regular root and support. -/
def keyHub (i : Key (More n)) : Hub n :=
  ⟨(i.native,i.skin),i.native_mem⟩

/-- No numerical keep or gauge mask in this regular field. The literal native
numbE supplies its strict healthy guard. -/
def regScalar (b : ℂ) (X : Hub n) (V : Pane n) : ℂ :=
  ∑ i : Key (More n), if keyHub i=X then
    (share:ℂ) *
      (- b * (Design.bulk clip:ℂ) *
       (((i.accrual V+i.accrual (Reef.echo V))/2 : ℝ):ℂ)
       +(fStar (faceValue V i.positive):ℂ))
    else 0

/-- Retain the original true 2B component and an original nonempty inventory.
The outer clamp (rather than this local kernel) tests X minus D. -/
def live (X : Force n) (V : Pane n) : Prop :=
  Ac.Spark (pad p) X.val.2 ∧ X.val.1.val.2 = region p X.val.2 ∧
    X.val.2 ⊆ RG.flags p.threshold V

def forceScalar (b : ℂ) (X : Force n) (V : Pane n) : ℂ :=
  if live p X V then
    ((X.val.1.val.2.card : ℂ)⁻¹) *
    Complex.exp (- b * (charge clip p X.val.2 V:ℂ)) *
    ∏ q : Face (Per (More n)), if ¬Disjoint (touched q) X.val.2 then
      (cStar (faceValue V q):ℂ) else 1
  else 0

/-- Actual real and imaginary correction bank, in the author's Pair convention.
All ciphertext columns except the empty one are zero. -/
def pair (b : ℂ) : Pair (Corr n) :=
  ((fun X V => (regScalar clip fStar b X V).re • (1 : Cipher n),
    fun X U => (forceScalar p clip cStar b X U.1).re • (1 : Cipher n)),
   (fun X V => (regScalar clip fStar b X V).im • (1 : Cipher n),
    fun X U => (forceScalar p clip cStar b X U.1).im • (1 : Cipher n)))

theorem reg_entire (X : Hub n) (V : Pane n) :
    Differentiable ℂ (fun b => regScalar clip fStar b X V) := by
  unfold regScalar
  apply Differentiable.fun_sum
  intro i _
  split_ifs
  · fun_prop
  · fun_prop

theorem force_entire (X : Force n) (V : Pane n) :
    Differentiable ℂ (fun b => forceScalar p clip cStar b X V) := by
  unfold forceScalar
  split_ifs
  · fun_prop
  · fun_prop

/-- The actual Pair plus/minus proof pattern from Retag.Arrival.top_holo. -/
private lemma scalar_holo (Z : Set ℂ) (H : IsOpen Z) (G : ℂ → ℂ)
    (hg : DifferentiableOn ℂ G Z) :
    Holo Z (fun z => ((G z).re • (1:Cipher n),(G z).im • (1:Cipher n))) := by
  dsimp only [Holo,Pair.plus,Pair.minus]
  simp_rw [← Complex.coe_smul,smul_smul,← add_smul,← sub_smul]
  simp_rw [mul_comm Complex.I,Complex.re_add_im]
  constructor
  · exact hg.smul (differentiableOn_const _)
  have hp : DifferentiableOn ℂ (starRingEnd ℂ ∘ G ∘ starRingEnd ℂ)
      ((starRingEnd ℂ) ⁻¹' Z) := fun z hz =>
    (differentiableAt_conj_conj_iff.mpr ((hg _ hz).differentiableAt
      (H.mem_nhds hz))).differentiableWithinAt
  apply (hp.smul (differentiableOn_const (1:Cipher n))).congr
  intro y _
  congr 1
  apply Complex.ext <;> simp [Complex.mul_re,Complex.mul_im]

theorem pair_holo (Z : Set ℂ) (H : IsOpen Z) (f : ℂ → ℂ)
    (hf : DifferentiableOn ℂ f Z) :
    HoloCorr (s:=n) Z (pair p clip cStar fStar ∘ f) := by
  constructor
  · intro i V
    exact scalar_holo Z H _ ((reg_entire clip fStar i V).comp_differentiableOn hf)
  · intro i V
    exact scalar_holo Z H _ ((force_entire p clip cStar i V.1).comp_differentiableOn hf)

/- Both trial scalar functions have real coefficients at fixed real gauge field;
a real trial therefore has zero imaginary correction. -/
theorem reg_star (b : ℂ) (X : Hub n) (V : Pane n) :
    regScalar clip fStar (starRingEnd ℂ b) X V =
      starRingEnd ℂ (regScalar clip fStar b X V) := by
  unfold regScalar
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _=>?_
  split_ifs <;> simp [map_mul,map_neg]

theorem force_star (b : ℂ) (X : Force n) (V : Pane n) :
    forceScalar p clip cStar (starRingEnd ℂ b) X V =
      starRingEnd ℂ (forceScalar p clip cStar b X V) := by
  unfold forceScalar
  split_ifs
  · simp only [map_mul,Complex.exp_conj,map_neg,map_inv,Complex.conj_ofReal,map_natCast,map_prod]
    congr 2
    apply Finset.prod_congr rfl
    intro q _
    split_ifs <;> simp
  · simp

theorem pair_real (b : ℝ) : (pair p clip cStar fStar (b:ℂ)).2=0 := by
  have hr (X:Hub n) (V:Pane n) : (regScalar clip fStar (b:ℂ) X V).im=0 := by
    apply Complex.conj_eq_iff_im.mp
    simpa using (reg_star clip fStar (b:ℂ) X V).symm
  have hk (X:Force n) (V:Pane n) : (forceScalar p clip cStar (b:ℂ) X V).im=0 := by
    apply Complex.conj_eq_iff_im.mp
    simpa using (force_star p clip cStar (b:ℂ) X V).symm
  apply Prod.ext
  · funext X V
    simp [pair,hr]
  · funext X V
    simp [pair,hk]

/- Actual typed PressB/ForceB local and numeric fields are still required.
The original generic Branch uses this pair as start after admission. -/
end SmoothScalarTop
end YM.CF.Py.Rate
end
