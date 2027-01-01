import ChargeLimit.Bulk.Normalize

/-! The restricted readout is a normalized correlation in its own finite ensemble. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Bulk

open Minor (fermionic bosonic loss)
open Force (action faces)
variable {N : ℕ+} {β r t d A B K C z a b q : ℝ} {c : SU2 → ℝ} {U : GaugeField (N*2)}
open ChargeLimit.Finite Ordered
open Contact (weighted)
open scoped SchwartzMap
variable {k : ℕ} {O : GaugeField (N*2) → Grassmann N}
open Cubes
variable {L : Regulators}
variable {w : ℕ → ℝ}

def normalized (H : Estimates L.c) (w : ℕ → ℝ)
    (l : Fin k → Paper.Field) (f : 𝓢(Points k,ℂ)) (n : ℕ) :=
  restricted (L:=L) H w l n f / (share H (L.N n) (L.β n) (w n) : ℂ)

theorem formula_normalized (hl : L.Scaling) (H : Estimates L.c) (w : ℕ → ℝ)
    (l : Fin k → Paper.Field) (f : 𝓢(Points k,ℂ)) (n : ℕ) :
    normalized (L:=L) H w l f n =
      ∑ x : Fin k → Lattice (L.N n), (L.a n:ℂ)^(4*k) * f (Cubes.sample (L.a n) x) *
        (sliced H (L.β n) (w n) (letters (L.Z n) l x) /
          sliced H (L.β n) (w n) (fun _ : GaugeField (L.N n*2) => 1)) := by
  change reading _ _ _ _ _ _ _ _ / _ = _
  rw [reading,Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => by
    rw [mul_div_assoc,denominator _ _ _ hl.cutoff]

lemma truncation (hl : L.Scaling) (H : Estimates L.c) (hw : Fits L w)
    (l : Fin k → Paper.Field) (f : 𝓢(Points k,ℂ)) :
    Tendsto (fun n => L.functional l n f - restricted (L:=L) H w l n f) atTop (𝓝 0) :=
  (show Continuous (fun D : 𝓢(Points k,ℂ) →L[ℂ] ℂ => D f) from
    continuous_eval_const _).continuousAt.tendsto.comp (strong hl H w l (hw.vanishes l))

end ChargeLimit.Bulk
