import ChargeLimit.GLTransport
import ChargeLimit.GLChargedFace

/-! The two Fourier waves sampled on the stored links. Reversed links use their positive-link origins. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop

open Matrix
open Annulus (axis)
open Infrared (z evenPart oddPart)
variable {i j k a b c d m n : Fin 4} {r s t l h g μ L : ℝ} {u v w : Space}
variable {p q : Fin 4}
open Complex (I)
variable {α δ x y X Y J K : ℂ}
open NormedSpace (exp)
variable {A B C D F G : Two} {f g : ℂ → Two}

def sample (i : Fin 4) (r : ℝ) (w : Space) (m n : Fin 4) : Vec :=
  ![inc m i, z r w m * inc n i, z r w n * inc m i, inc n i]

def background (i : Fin 4) (r : ℝ) (w : Space) (m n : Fin 4) (x y : ℂ) : Vec :=
  fun p => x * sample i r w m n p + y * sample i r (-w) m n p

lemma background_prefix (i : Fin 4) (r : ℝ) (w : Space) (m n : Fin 4) (x y : ℂ) (p : Fin 4) :
    prefixAngles (background i r w m n x y) p =
      x * transport i r w m n p + y * transport i r (-w) m n p := by
  fin_cases p <;> simp [prefixAngles,background,sample,transport] <;> ring

def row (c : Root) (r : ℝ) (v : Space) (a m n : Fin 4) : Legs :=
  fun p => star (leg r v a m n p) • leftColor c

def column (c : Root) (r : ℝ) (u : Space) (b m n : Fin 4) : Legs :=
  fun q => leg r u b m n q • rightColor c

lemma acted_scale (x y : ℂ) (A : Two) : acted x (y • A) = y • acted x A := by
  rw [acted,mul_smul_comm,smul_mul_assoc]; rfl

end ChargeLimit.VectorLoop
