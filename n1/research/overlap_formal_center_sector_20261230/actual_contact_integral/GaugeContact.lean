import GaugeRows

/-! Integrated physical source and mixed formula. The mixed entries and
all saturation tests remain inside a single gauge integration. -/
set_option autoImplicit false
noncomputable section
open Contact1655 Actual1655 Majorana1655 Finset
open scoped Matrix Polynomial
namespace Gauge1655
variable {Ω I R : Type} {G : IntGood Ω} [Fintype I] [LinearOrder I]
variable (d : Data G I R) (e : Frame I) (u v : ℂ) (es os : List R)

def dual (x : Ω) := dualRows (-d.C) u (es.map (d.probe x))
def plain (x : Ω) := ordinaryRows v (os.map (d.probe x))
def poly (x : Ω) :=
  fullP e (d.C * d.D x) d.C (dual d u es x) (plain d v os x)
def moving (x : Ω) :=
  dSource e (d.C * d.D x) d.C (dual d u es x) (plain d v os x)
def reduced (x : Ω) (k : ℕ) :=
  (-1:ℂ)^((es.length + os.length).choose 2) *
    pair (dual d u es x).reverse (plain d v os x)
      (fun t => (ordP e (d.C * d.D x) d.C t).coeff k)
def minorAt (x : Ω) :=
  Contact1655.minor (dual d 1 es x) (os.map (d.probe x))

theorem actualSource (x : Ω) (m : ℂ) :
    value d u v es os x m =
      source (skewBlock d x m) (dual d u es x) (plain d v os x) := by
  have k : (-d.C)ᵀ = -(-d.C) := by rw [Matrix.transpose_neg,d.skew]
  rw [value,physical_eq d.C _ _ d.inv k (d.start x) d.skew]
  exact as_prescribed _ _ _ _ (fun _ => rfl)

theorem evalPoly (x : Ω) (m : ℂ) :
    (poly d e u v es os x).eval m = value d u v es os x m := by
  rw [poly,fullP_eval _ _ _ (d.start x) d.skew,actualSource]
  rfl

theorem coeffMoving (x : Ω) : (poly d e u v es os x).coeff 1 = moving d e u v es os x :=
  coefficient_eq _ _ _ (d.start x) d.skew _ _

theorem coeffMixed (x : Ω) (k : ℕ) :
    (poly d e u v es os x).coeff k = reduced d e u v es os x k := by
  rw [poly,fullP_coeff]
  simp only [reduced,dual,dualRows,plain,ordinaryRows,List.length_map]

theorem coeffBalanced (uv : u*v = 1) (bal : es.length = os.length) (x : Ω) (k : ℕ) :
    (poly d e u v es os x).coeff k =
      minorAt d es os x * (ordP e (d.C * d.D x) d.C []).coeff k := by
  letI : Infinite ℂ := Infinite.of_injective (fun n : ℕ => (n : ℂ)) Nat.cast_injective
  have len : (dual d u es x).length = (plain d v os x).length := by
    simp [dual,dualRows,plain,ordinaryRows,bal]
  have eq : poly d e u v es os x =
      Polynomial.C (minorAt d es os x) * ordP e (d.C * d.D x) d.C [] := by
    apply Polynomial.funext
    intro m
    rw [evalPoly,actualSource,skewBlock,
      balanced _ (affine_skew _ _ (d.start x) d.skew m) _ _ len,Polynomial.eval_mul,
      Polynomial.eval_C,ordP_eval _ _ _ (d.start x) d.skew,dual,plain,
      minor_physical _ _ _ uv]
    rfl
  rw [eq, Polynomial.coeff_C_mul]

theorem coeffOdd (uv : u*v = 1) (bal : es.length = os.length)
    (n : ℕ) (size : Fintype.card I = 2*n) (x : Ω)
    (hz : exponential (d.C * d.D x) univ = 0) :
    value d u v es os x 0 = 0 ∧
    moving d e u v es os x = minorAt d es os x *
      saturation (numerator false (d.C * d.D x) d.C n [] e.slots) (unitAt 1) := by
  have len : (dual d u es x).length = (plain d v os x).length := by
    simp [dual,dualRows,plain,ordinaryRows,bal]
  have h := odd_balanced polynomialCalculus e _ _ (d.start x) d.skew _ _ len n size hz
  rw [actualSource,skewBlock,at0,moving]
  rw [dual,plain,minor_physical _ _ _ uv] at h
  exact h

variable (w : Ω → ℂ)
def localP (x : Ω) := Polynomial.C (w x) * poly d e u v es os x

/-- Includes integrability of each displayed expression in the Bochner model. -/
structure Law (P : ℂ[X]) : Prop where
  integral : Integrated G (fun x m => w x * value d u v es os x m)
    (localP d e u v es os w) P
  mixed : ∀ k, G.good (fun x => w x * reduced d e u v es os x k) ∧
    P.coeff k = G.integrate (fun x => w x * reduced d e u v es os x k)
  derivative : G.good (fun x => w x * moving d e u v es os x) ∧
    P.coeff 1 = G.integrate (fun x => w x * moving d e u v es os x)
  balanced : u*v = 1 → es.length = os.length → ∀ k,
    let q := fun x => w x * (minorAt d es os x * (ordP e (d.C * d.D x) d.C []).coeff k)
    G.good q ∧ P.coeff k = G.integrate q
  odd : u*v = 1 → es.length = os.length → ∀ n, Fintype.card I = 2*n →
    (∀ x, w x ≠ 0 → exponential (d.C * d.D x) univ = 0) →
    let q := fun x => w x * (minorAt d es os x *
      saturation (numerator false (d.C * d.D x) d.C n [] e.slots) (unitAt 1))
    P.eval 0 = 0 ∧ G.good q ∧ P.coeff 1 = G.integrate q

theorem integrateContact (hw : G.good w) : ∃ P, Law d e u v es os w P := by
  obtain ⟨P,i⟩ := integrateSeries (seriesMul (seriesFixed G hw) (seriesPhysical d u v es os))
    (localP d e u v es os w) (by
      intro x m
      simp only [localP,Polynomial.eval_mul,Polynomial.eval_C,evalPoly])
  have all (k : ℕ) :
      G.good (fun x => w x * (poly d e u v es os x).coeff k) ∧
      P.coeff k = G.integrate (fun x => w x * (poly d e u v es os x).coeff k) := by
    simpa only [localP,Polynomial.coeff_C_mul] using And.intro
      (i.allOrders.regular k) (i.coefficients k)
  refine ⟨P,i,?_,?_,?_,?_⟩
  · intro k
    simpa only [coeffMixed] using all k
  · simpa only [coeffMoving] using all 1
  · intro uv bal k
    simpa only [coeffBalanced d e u v es os uv bal] using all k
  · intro uv bal n size hz
    have zero (x : Ω) : w x * value d u v es os x 0 = 0 := by
      by_cases h : w x = 0
      · rw [h,zero_mul]
      rw [(coeffOdd d e u v es os uv bal n size x (hz x h)).1,mul_zero]
    have eq (x : Ω) : w x * (poly d e u v es os x).coeff 1 =
        w x * (minorAt d es os x *
          saturation (numerator false (d.C * d.D x) d.C n [] e.slots) (unitAt 1)) := by
      by_cases h : w x = 0
      · rw [h,zero_mul,zero_mul]
      rw [coeffMoving,(coeffOdd d e u v es os uv bal n size x (hz x h)).2]
    exact ⟨by simpa only [zero,intZero] using i.polynomial 0,
      by simpa only [eq] using all 1⟩

/-- Integrability is available *before* cancellation, for any matching
contribution or extra finite product of moving rows and contacts. -/
theorem integrateTerm {f : Ω → ℂ → ℂ} (hw : G.good w) (hf : Series G f) :
    ∃ p P, Integrated G (fun x m => w x * f x m) p P := by
  have h := seriesMul (seriesFixed G hw) hf
  obtain ⟨p,hp,_⟩ := h
  exact ⟨p, integrateSeries (seriesMul (seriesFixed G hw) hf) p (fun x m => (hp x m).symm)⟩

end Gauge1655
