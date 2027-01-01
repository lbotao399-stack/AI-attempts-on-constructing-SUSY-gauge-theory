import XuGap.AngularBoost

/-!
# Deriving the half-unit weight of both inner variations

Use the boost law for the field and the intertwining of each
charge on the external bands. The compressed push need not
preserve products.
-/

noncomputable section

open MeasureTheory Real Filter Topology

open scoped SchwartzMap FourierTransform ContDiff ENat InnerProductSpace

namespace XuGap

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
  {E j K : ℝ} {A : Momentum → Spatial → Y}

def FiniteWaves.map (w : FiniteWaves Momentum Y) (L : Y →L[ℂ] Y) : FiniteWaves Momentum Y :=
  ⟨w.size,w.freq,fun n i => L (w.coeff n i)⟩

theorem FiniteWaves.eval_map (w : FiniteWaves Momentum Y) (L : Y →L[ℂ] Y) (n : ℕ)
    (φ : Momentum → ℂ) : (w.map L).eval n φ = L (w.eval n φ) := by
  simp only [FiniteWaves.map,FiniteWaves.eval,map_sum,map_smul]

def BoostOrbit.map (w : BoostOrbit E A) (L : Y →L[ℂ] Y) :
    BoostOrbit E (fun x y => L (A x y)) where
  axes := w.axes
  time := w.time
  waves := w.waves.map L
  bound := ‖L‖*w.bound
  bounded n x y := by
    rw [FiniteWaves.eval_map]
    exact (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (w.bounded n x y) (norm_nonneg _))
  limit x y := by
    simp_rw [FiniteWaves.eval_map]
    exact L.continuous.continuousAt.tendsto.comp (w.limit x y)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {B : Momentum → H →L[ℂ] H} {Q V : H →L[ℂ] H}

end XuGap
