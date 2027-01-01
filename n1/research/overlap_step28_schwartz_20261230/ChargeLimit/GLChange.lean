import ChargeLimit.GLAngular

/-! Changing radial charts and the sign of the relative mass in one covariance law. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
variable {A B D : Type} {P Q : Jet A B} {T : Jet B D} {J : Jet A A} {F : Symbol A}

structure Change where
  r : ℝ
  h : ℝ
  R : ℝ
  H : ℝ
  t : ℝ
  nz : t ≠ 0
  radius : R*t = r
  mass : H^2 = t^2*h^2

def Change.c (e : Change) : ℂ := e.t
def Change.d (e : Change) : ℂ := e.c⁻¹

lemma Change.cn (e : Change) : e.c ≠ 0 := Complex.ofReal_ne_zero.mpr e.nz
lemma Change.cancel (e : Change) : e.d * e.c = 1 := inv_mul_cancel₀ e.cn
lemma Change.sq (e : Change) : e.d^2 * e.c^2 = 1 := by rw [← mul_pow,e.cancel,one_pow]
lemma Change.star_c (e : Change) : star e.c = e.c := Complex.conj_ofReal _
lemma Change.star_d (e : Change) : star e.d = e.d := by rw [d,star_inv₀,e.star_c]
lemma Change.cm (e : Change) : (e.H:ℂ)^2 = e.c^2 * (e.h:ℂ)^2 := by
  unfold c
  exact_mod_cast e.mass

structure Scales (e : Change) (P : Jet A B) (a : ℂ) : Prop where
  base : ∀ u, P.base e.R e.H (e.t • u) = a • P.base e.r e.h u
  hop : ∀ u w, P.hop e.R e.H (e.t • u) (e.t • w) = (e.d*a) • P.hop e.r e.h u w
  both : ∀ u w, P.both e.R e.H (e.t • u) (e.t • w) = (e.d^2*a) • P.both e.r e.h u w

def ScaleSymbol (e : Change) (F : Symbol A) (a : ℂ) : Prop :=
  ∀ u, F e.R e.H (e.t • u) = a • F e.r e.h u

def Change.raw (hr : r ≠ 0) (h : ℝ) : Change :=
  ⟨r,h,1,r*h,r,hr,one_mul r,mul_pow r h 2⟩

def Change.reflect (r h : ℝ) : Change :=
  ⟨r,h,r,-h,1,one_ne_zero,mul_one r,by simp⟩

end ChargeLimit.VectorLoop
