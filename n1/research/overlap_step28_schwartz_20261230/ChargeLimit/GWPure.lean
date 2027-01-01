import ChargeLimit.GWCharacter

/-! A real scalar potential describes the longitudinal probes, and its differences telescope around each face. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.FlatGauge

open Matrix
open Infrared (z)
open FiniteDet (momentum coeff signal)
open Screening (Sites mesh)
open RealWave (R W G Q energy link corners)
variable {N : ℕ+} {i j a b m n p q : Fin 4} {c : Root}
  {k l x y : Lattice N} {h t : ℝ} {f g : Sites N}

def Pure (f : Sites N) (i : Fin 4) (t : ℝ) (g : Sites N) :=
  ∀ x a, link f i t x a = (g x:ℂ) - (g (x+unitStep a):ℂ)

def potential (cut : Lattice N) (i : Fin 4) (s : Bool) (t : ℝ) (x : Lattice N) :=
  (-1/2:ℝ) * (Screening.part s (Screening.primitive cut i x) * t)

lemma longitudinal (hn : 1 < N.val) (cut : Lattice N) (i : Fin 4) (s : Bool) (t : ℝ) :
    Pure (Screening.shape cut i s) i t (potential cut i s t) := by
  intro x a
  have he := Screening.primitive_step hn cut x i a
  rw [link,RealWave.angle,potential,potential,← Complex.ofReal_sub,← mul_sub,← sub_mul]
  cases s <;> simp only [Screening.part,Screening.shape,Screening.sinSite,Screening.cosSite,
    Bool.false_eq_true,if_false,if_true,← Complex.sub_re,← Complex.sub_im,he,inc] <;>
    split <;> simp

lemma Pure.prefix (hf : Pure f i t g) (x : Lattice N) (m n p : Fin 4) :
    prefixAngles (corners f i t x m n) p =
      (g x:ℂ) - (g (origin x m n p):ℂ) := by
  have he : x + unitStep m + unitStep n = x + unitStep n + unitStep m := by abel
  unfold Pure at hf
  fin_cases p <;> simp [corners,prefixAngles,origin,hf,he]

def phase (c : Root) (g : Sites N) (x : Lattice N) :=
  Complex.exp ((charge c:ℂ)*Complex.I * (g x:ℂ))

lemma star_phase (c : Root) (g : Sites N) (x : Lattice N) :
    star (phase c g x) = Complex.exp (-((charge c:ℂ)*Complex.I*(g x:ℂ))) := by
  rw [phase,Complex.star_def,← Complex.exp_conj]
  simp

lemma phase_unit (c : Root) (g : Sites N) (x : Lattice N) :
    star (phase c g x) * phase c g x = 1 := by
  rw [star_phase,phase,← Complex.exp_add,neg_add_cancel,Complex.exp_zero]

end ChargeLimit.VectorLoop.FlatGauge
