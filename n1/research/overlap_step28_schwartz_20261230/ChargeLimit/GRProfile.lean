import ChargeLimit.GRSignal
import ChargeLimit.GRGenerating
import ChargeLimit.APGauge

/-! The two real site fields sample the same link curves as the antiperiodic determinant. -/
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

def direction (s : Bool) := if s then sine else cosine

def pathAt (s : Bool) (t : ℝ) : Pair := t • direction s

def site (N : ℕ+) (j : Fin 4) (d : ℤ) (s : Bool) : Sites N :=
  fun x => part s (signal (FiniteDet.wave N j d) x)

def angle (f : Sites N) (t : ℝ) (x : Lattice N) := (-1/2:ℝ) * (f x * t)

def link (f : Sites N) (i : Fin 4) (t : ℝ) (x : Lattice N) (a : Fin 4) :=
  (angle f t x : ℂ) * inc a i

theorem link_eq (f : Sites N) (i : Fin 4) (t : ℝ) (x : Lattice N) (a : Fin 4) :
    torus (link f i t x a) = (Tree.lift (Screening.probe i f) t (x,a)).val := by
  rw [Screening.probe_eq,link]
  by_cases e : a = i
  · rw [if_pos e,inc,if_pos e,mul_one,torus_real]
    rfl
  simp [inc,e,torus_zero,Tree.axis,Adapter.old,arc_zero]

lemma first (N : ℕ+) (j : Fin 4) (s : Bool) :
    site N j 1 s = shape (opposite N) j s := by
  funext x
  cases s <;> simp [site,signal_at,part,shape,Screening.cosSite,Screening.sinSite]

lemma invariant (s : Bool) (t : ℝ) : reflect (pathAt s t) = pathAt s t := by
  have he : conj (4:ℂ) = 4 := by rw [show (4:ℂ) = ((4:ℕ):ℂ) by norm_num,map_natCast]
  cases s <;> simp [he,reflect,pathAt,direction,cosine,sine,e₁,e₂,Complex.real_smul,Prod.smul_mk]

lemma angle_eq (N : ℕ+) (j : Fin 4) (d : ℤ) (s : Bool) (t : ℝ) (x : Lattice N) :
    (angle (site N j d s) t x : ℂ) =
      (pathAt s t).2 * signal (FiniteDet.wave N j d) x +
        (pathAt s t).1 * signal (-FiniteDet.wave N j d) x := by
  rw [conjugate]
  cases s <;> apply Complex.ext <;>
    simp [site,angle,part,pathAt,direction,cosine,sine,e₁,e₂,Complex.real_smul,
      Complex.mul_re,Complex.mul_im] <;> ring

end ChargeLimit.VectorLoop.RealWave
