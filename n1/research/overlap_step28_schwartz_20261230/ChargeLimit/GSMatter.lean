import ChargeLimit.GHStep

/-! The literal AP log ratio on the real pair has the prescribed quadratic limit and positive factors near zero. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.VectorLoop.Secant

open Matrix
open Screening (Sites mesh mesh_pos)
open RealWave (R W G Q energy link corners waves)
variable {N : ℕ+} {i j a b k l : Fin 4} {c : Root}
  {x y : Lattice N} {h t m : ℝ} {f : Sites N} {s : Bool}
open Fluctuation (pf)
open HardStep (mode)
open BoxLaw (matterRatio)
open Thermal.Vacuum (logPf curvature secant)
variable {w : SU2 → ℝ}

def path (N : ℕ+) (i j : Fin 4) (s : Bool) :=
  Tree.lift (mode i j s N)

def Positive (N : ℕ+) (i j : Fin 4) (t : ℝ) :=
  0 < pf (1 : GaugeField N) ∧ ∀ s, 0 < pf (path N i j s t)

lemma near (N : ℕ+) (i j : Fin 4) : ∀ᶠ t in 𝓝 0, Positive N i j t := by
  obtain ⟨c,hc,_⟩ := BoxLaw.calibration
  have ht (s : Bool) : ∀ᶠ t in 𝓝 0, 0 < pf (path N i j s t) :=
    Thermal.Vacuum.near hc (Tree.lifted (mode i j s N))
  have hh := (ht false).self_of_nhds
  rw [path,(Tree.lifted _).cold] at hh
  exact (eventually_all.mpr ht).mono fun _ h => ⟨hh,h⟩

lemma log_eq (hp : Positive N i j t) :
    Real.log (matterRatio i j N t) / t^2 =
      secant (path N i j false) t + secant (path N i j true) t := by
  have ht := hp.2 true
  have hf := hp.2 false
  have hc := hp.1
  change Real.log (pf (path N i j false t) * pf (path N i j true t) /
      pf (1:GaugeField N)^2) / t^2 = _
  rw [Real.log_div (mul_pos hf ht).ne' (pow_pos hc 2).ne',Real.log_mul hf.ne' ht.ne',Real.log_pow]
  simp only [secant,logPf,pf,Nat.cast_ofNat]
  ring

theorem logarithm (N : ℕ+) (i j : Fin 4) :
    Tendsto (fun t => Real.log (matterRatio i j N t) / t^2) (𝓝[≠] 0)
      (𝓝 (Screening.vacuum (opposite N) i j)) := by
  obtain ⟨c,hc,_⟩ := BoxLaw.calibration
  have hu (s : Bool) := Thermal.Vacuum.variation hc
    (Thermal.Model.lifted (mode i j s N)) (Tree.lifted (mode i j s N))
  refine ((hu false).add (hu true)).congr' ?_
  filter_upwards [(near N i j).filter_mono nhdsWithin_le_nhds] with t ht using (log_eq ht).symm

end ChargeLimit.VectorLoop.Secant
