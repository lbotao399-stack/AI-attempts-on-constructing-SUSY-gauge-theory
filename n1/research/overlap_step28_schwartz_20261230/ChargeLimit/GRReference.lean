import ChargeLimit.GRLinks

/-! Real link matrices using the ordinary conjugate transpose and genuine relative log norms. -/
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

def G (f : Sites N) (i : Fin 4) (c : Root) (h t : ℝ) :=
  (R f i c t)ᴴ * R f i c t + (h:ℂ)^2 • (1 : Mat (Lattice N × Sc) (Lattice N × Sc))

def Q (f : Sites N) (i : Fin 4) (c : Root) (h t : ℝ) :=
  let T := (h:ℂ)^2 • (G f i c h t)⁻¹
  let S := 1 + T + T*T + T*T*T
  W f i c t + (R f i c t * S * S * (R f i c t)ᴴ + (h:ℂ)^2 • copies (T*T*T))

def energy (f : Sites N) (i : Fin 4) (h t : ℝ) :=
  ∑ c, (Real.log ‖(Q f i c h t).det / (Q f i c h 0).det‖ / 2 -
    Real.log ‖(G f i c h t).det / (G f i c h 0).det‖)

def pair (N : ℕ+) (i j : Fin 4) (h : ℝ) (d : ℤ) :=
  Screening.quad (energy (site N j d false) i h) + Screening.quad (energy (site N j d true) i h)

lemma scalar_eq (N : ℕ+) (c : Root) (i j : Fin 4) (h : ℝ) (d : ℤ) (s : Bool) (t : ℝ) :
    scalar N c i j h d (pathAt s t) = G (site N j d s) i c h t := by
  rw [scalar,backward_eq,forward_eq,G]

lemma tensor_eq (N : ℕ+) (c : Root) (i j : Fin 4) (h : ℝ) (d : ℤ) (s : Bool) (t : ℝ) :
    tensor N c i j h d (pathAt s t) = Q (site N j d s) i c h t := by
  simp only [tensor,regulate,forward_eq,backward_eq,scalar_eq,wilson_eq,Q]

lemma zero_path (s : Bool) : pathAt s 0 = 0 := zero_smul _ _

theorem energy_eq (N : ℕ+) (i j : Fin 4) (h : ℝ) (d : ℤ) (s : Bool) :
    energy (site N j d s) i h = line (generating N i j h d) (direction s) := by
  funext t
  change _ = (generating N i j h d (pathAt s t)).re
  simp only [energy,generating,sector,relative,Complex.re_sum,Complex.sub_re,half_re,
    Complex.log_re,← zero_path s,scalar_eq,tensor_eq]

theorem pair_eq (N : ℕ+) (i j : Fin 4) (hh : h ≠ 0) (d : ℤ) :
    pair N i j h d = FiniteDet.mixed (full N i j h d) / 8 := by
  rw [pair,energy_eq,energy_eq]
  exact paired N i j hh d

end ChargeLimit.VectorLoop.RealWave
