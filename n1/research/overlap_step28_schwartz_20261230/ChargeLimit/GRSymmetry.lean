import ChargeLimit.GRReference

/-! Reversing the external momentum interchanges the waves and changes the sign only of the sine path. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.RealWave

open Matrix
open FiniteDet
variable {i j : Fin 4} {h m t : ℝ} {d : ℤ} {c : Root} {N : ℕ+}
open scoped ComplexConjugate
open Screening (mesh tone rootOf phaseOf)
open Infrared (z)
variable {a b : Fin 4} {w : Space}
open Screening (Sites part shape)
variable {x : Lattice N} {s : Bool}
variable {f : Sites N}

lemma neg_link (f : Sites N) (i : Fin 4) (t : ℝ) (x : Lattice N) (a : Fin 4) :
    link (-f) i t x a = link f i (-t) x a := by simp [link,angle]

lemma neg_energy (f : Sites N) (i : Fin 4) (h t : ℝ) :
    energy (-f) i h t = energy f i h (-t) := by
  simp only [energy,Q,G,R,W,corners,neg_link,neg_zero]

lemma neg_quad (f : Sites N) (i : Fin 4) (h : ℝ) :
    Screening.quad (energy (-f) i h) = Screening.quad (energy f i h) := by
  rw [show energy (-f) i h = fun t => energy f i h (-t) from funext (neg_energy f i h)]
  have he : ∀ F : ℝ → ℝ, deriv (fun x => F (-x)) = -(fun x => deriv F (-x)) :=
    fun F => funext (fun x => deriv_comp_neg F x)
  rw [Screening.quad,Screening.quad,he,deriv.neg,deriv_comp_neg,neg_zero,neg_neg]

lemma pair_neg (N : ℕ+) (i j : Fin 4) (h : ℝ) (d : ℤ) :
    pair N i j h (-d) = pair N i j h d := by
  have hc : site N j (-d) false = site N j d false := by
    funext x
    simp [site,part,wave_neg,conjugate]
  have hs : site N j (-d) true = -site N j d true := by
    funext x
    simp [site,part,wave_neg,conjugate]
  rw [pair,pair,hc,hs,neg_quad]

theorem mixed_neg (N : ℕ+) (i j : Fin 4) (hh : h ≠ 0) (d : ℤ) :
    FiniteDet.mixed (full N i j h (-d)) = FiniteDet.mixed (full N i j h d) := by
  have he := pair_neg N i j h d
  rw [pair_eq N i j hh,pair_eq N i j hh] at he
  linarith

end ChargeLimit.VectorLoop.RealWave
