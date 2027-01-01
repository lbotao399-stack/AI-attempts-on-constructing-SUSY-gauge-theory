import ChargeLimit.GWInverse
import ChargeLimit.GWWilson

/-! Exact unitary equivalence of the full real matrices in a longitudinal background, including the complete background ghost inverse. -/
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

def change (c : Root) (g : Sites N) := Uop (phase c g)

lemma unitarity (c : Root) (g : Sites N) : (change c g)ᴴ * change c g = 1 :=
  unit (phase_unit c g)

lemma Pure.gradient (hf : Pure f i t g) (c : Root) :
    Same (change c g) (R f i c t) (R f i c 0) := by
  unfold Same
  ext ⟨k,a⟩ ⟨l,b⟩
  cases b
  rw [entry]
  exact hf.test_R c a k l

lemma Pure.wilson (hf : Pure f i t g) (c : Root) :
    Same (change c g) (W f i c t) (W f i c 0) := by
  unfold Same
  ext ⟨k,a⟩ ⟨l,b⟩
  rw [entry]
  exact hf.test_W c a b k l

lemma Pure.ghost (hf : Pure f i t g) (c : Root) (h : ℝ) :
    Same (change c g) (G f i c h t) (G f i c h 0) := by
  have hr := hf.gradient c
  have hu := unitarity c g
  exact (hr.adj.mul hr hu).add ((same_one Sc hu).scale _)

theorem Pure.vector (hf : Pure f i t g) (c : Root) (h : ℝ) :
    Same (change c g) (Q f i c h t) (Q f i c h 0) := by
  have hu := unitarity c g
  have hr := hf.gradient c
  have ht := ((hf.ghost c h).inv hu).scale ((h:ℂ)^2)
  have h₂ := ht.mul ht hu
  have h₃ := h₂.mul ht hu
  have hs := (((same_one Sc hu).add ht).add h₂).add h₃
  exact (hf.wilson c).add
    (((((hr.mul hs hu).mul hs hu).mul hr.adj hu)).add (h₃.copies.scale _))

end ChargeLimit.VectorLoop.FlatGauge
