import PriceExtension
import YM.CF.Vp929.Budget.Arith

/-! # The two real charges at one complex inverse coupling -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 24000
set_option maxRecDepth 7000

namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson YM.RG
open YM.CF.Cube YM.CF.Skye YM.CF.Scree YM.CF.Tulip YM.CF.Ione
open YM.CF.Py YM.CF.Py.Rate YM.CF.Vale YM.CF.Vale.Grace
open YM.CF.Thera YM.CF.Paige YM.CF.Spire YM.CF.Peaks YM.CF.Dial YM.Tree
open Cascade YM.CF.Haro YM.CF.Beau
open Filter MeasureTheory ConnectedCutoff
open scoped Matrix.Norms.L2Operator ContDiff
attribute [local instance] opCStarAlgebra
noncomputable section

variable {n : Side} {a : BudgetPoint} {I : Interest n}
    {j L : ℕ} {h u y : ℝ} {F : RegBudget n} {G : ForceBudget n}

/-- Vanishing at the identity kills every stack of reference arrays,
including those that wrap around the torus. -/
theorem price_charged (hi : IncX Utrue F a h u) (hd : Dark Utrue G a h u)
    (hs : Scree.Standard a F j I.M) (hz : ∀ X, F X 1 = 0) :
    Charged a I j L h u (F,G) := by
  refine ⟨⟨hi,hd⟩,?_,?_⟩
  · intro X hn _
    exact ⟨hs.void1 X,hs.pot1 X hn⟩
  · have he : Haro.StackL F (Py.treeΘ a L) =
        Haro.StackL (0 : RegBudget n) (Py.treeΘ a L) := by
      unfold Haro.StackL
      refine Finset.sum_congr rfl fun X _ => ?_
      rw [hz X]
      rfl
    have hzero : Charged a I j L h 0 (0 : Corr n) := Charged.zero
    change Sour.BondL.mintv (Py.treeΘ a L) j I.M F
    unfold Sour.BondL.mintv
    rw [he]
    exact hzero.warp

theorem price_charged_force (hc : Charged a I j L h u (F,G))
    {G' : ForceBudget n} (hd : Dark Utrue G' a h u) :
    Charged a I j L h u (F,G') :=
  ⟨⟨hc.inc,hd⟩,hc.dawn,hc.warp⟩

theorem priceInk_sub (f : ℝ → ℝ) (b d : ℝ) :
    priceInk (n:=n) f b - priceInk f d = priceInk (fun _ => 0) (b-d) := by
  funext X V
  change priceInk f b X V - priceInk f d X V = priceInk (fun _ => 0) (b-d) X V
  rw [priceInk_scalar,priceInk_scalar,priceInk_scalar,← map_sub,← Finset.sum_sub_distrib]
  apply congrArg (priceScalar n)
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [priceCorrection,priceFace,Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
  ring

theorem priceInk_im (D : Clip) (f : ℝ → ℝ) (z : ℂ) :
    priceInk (n:=n) f ((z.re+z.im)*(1-D.direct)) - priceInk f (z.re*(1-D.direct)) =
      priceInk (fun _ => 0) (z.im*(1-D.direct)) := by
  rw [priceInk_sub,add_mul,add_sub_cancel_left]

theorem price_matched_pair {t : ℝ} {z : ℂ} (ht : t ≤ y/1000)
    (hz : 53/100*y ≤ z.re ∧ z.re ≤ 7/4*y ∧ |z.im| ≤ 3*t) :
    matchedX y z.re ∧ matchedX y (z.re + z.im) := by
  obtain ⟨h₁,h₂,h₃⟩ := hz
  obtain ⟨hl,hu⟩ := abs_le.mp h₃
  unfold matchedX
  constructor <;> constructor <;> linarith

def priceCorrPair (D : Clip) (f : ℝ → ℝ) (z : ℂ) (Z : Pair (ForceBudget n)) :
    Pair (Corr n) :=
  ((priceInk f (z.re*(1-D.direct)),Z.1),(priceInk (fun _ => 0) (z.im*(1-D.direct)),Z.2))

theorem priceCorrPair_real (D : Clip) (f : ℝ → ℝ) (b : ℝ) (G : ForceBudget n) :
    priceCorrPair D f (b : ℂ) (G,0) = ((priceInk f (b*(1-D.direct)),G),0) := by
  have h0 : priceInk (n:=n) (fun _ => 0) (0*(1-D.direct)) = 0 := by
    simpa only [Complex.ofReal_im,add_zero,sub_self] using
      (priceInk_im (n:=n) D f (b : ℂ)).symm
  simp only [priceCorrPair,Complex.ofReal_im,Complex.ofReal_re,h0] <;> rfl

/-- Each regular sample costs u. The imaginary regular part costs at most
twice u. The large-field parts satisfy their own bounds at v. -/
theorem price_step_charged (D : Clip) (f : ℝ → ℝ) (G : ℝ → ForceBudget n)
    (hc : ∀ b, matchedX y b → Charged a I j L h u (priceInk f (b*(1-D.direct)),G b))
    (hu : 0 ≤ u) (hh : 0 ≤ h) {z : ℂ} {t : ℝ} (ht : t ≤ y/1000)
    (hz : 53/100*y ≤ z.re ∧ z.re ≤ 7/4*y ∧ |z.im| ≤ 3*t)
    {v : ℝ} (hv : 2*u ≤ v) {Z : Pair (ForceBudget n)}
    (hZ : Both (fun X => Dark Utrue X a h v) Z) :
    Both (Charged a I j L h v) (priceCorrPair D f z Z) := by
  obtain ⟨hr,hi⟩ := price_matched_pair ht hz
  have h₁ := hc _ hr
  have h₂ := hc _ hi
  have h₃ : Charged a I j L h v
      (priceInk f ((z.re+z.im)*(1-D.direct)) - priceInk f (z.re*(1-D.direct)),
       G (z.re+z.im) - G z.re) := (h₂.sub h₁ hh).mono (by linarith)
  rw [priceInk_im] at h₃
  exact ⟨price_charged_force (h₁.mono (by linarith : u ≤ v)) hZ.1,
    price_charged_force h₃ hZ.2⟩

end
end Paper.Occupied
