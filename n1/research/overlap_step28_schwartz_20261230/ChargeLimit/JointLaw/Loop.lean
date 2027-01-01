import ChargeLimit.JointLaw.Measure

/-! In the reflected coordinates a face through the first axis is conjugate to an ordinary pivot square. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.JointLaw

open Step17Prep.Finite
open Force (action energy chord faces loop)
open Bulk (count mean dir rank vertices pivots square changeAt hit miss pivot)
open Haar (Edge Face)
open Plaquettes (rows marked marks frame axes place turn_cont move)
variable {N : ℕ+} {i j k d : Fin 4} {β r s t u A B C R : ℝ} {c : SU2 → ℝ}
  {U : GaugeField (N*2)} {x : Paper.Lattice N} {y : Paper.Lattice (N*2)}
  {e f : Edge (N*2)} {σ : Equiv.Perm (Fin 4)} {p q : Face}

def reflection (N : ℕ+) := Function.Involutive.toPerm _ (twice (N:=N))

def base (x : Paper.Lattice N) := reflect (x + unitStep 0)

def origin (N : ℕ+) := (Equiv.addRight (unitStep (N:=N) 0)).trans (reflection N)

lemma front (V : GaugeField N) (x : Paper.Lattice N) (hj : j ≠ 0) :
    plaquette (mirror V) (base x) 0 j =
      (V (x,0))⁻¹ * (plaquette V x j 0) * V (x,0) := by
  have he : x + unitStep 0 + unitStep j - unitStep 0 = x + unitStep j := by abel
  have hv : reflect (base x) = x + unitStep 0 := twice _
  simp only [plaquette,mirror,invert,edge,if_true,hj,if_false,forward,
    transverse _ hj,hv,he]
  group

lemma across (V : GaugeField N) (x : Paper.Lattice N) (hi : i ≠ 0) (hj : j ≠ 0) :
    plaquette (mirror V) (base x) i j =
      plaquette V (x + unitStep 0) i j := by
  simp only [plaquette,base,mirror,invert,edge,hi,hj,if_false,transverse _ hi,
    transverse _ hj,twice]

lemma front_chord (V : GaugeField N) (x : Paper.Lattice N) (hj : j ≠ 0) :
    chord (plaquette (mirror V) (base x) 0 j) = chord (plaquette V x 0 j) := by
  rw [front _ _ hj,Force.chord_cycle,← mul_assoc,mul_inv_cancel,one_mul,
    Plaquettes.reverse V x j 0]

lemma plane_sum (V : GaugeField N) (i j : Fin 4) :
    ∑ x, chord (plaquette (mirror V) x i j)^2 =
      ∑ x, chord (plaquette V x i j)^2 := by
  rw [← (origin N).sum_comp (fun x => chord (plaquette (mirror V) x i j)^2)]
  change ∑ x, chord (plaquette (mirror V) (base x) i j)^2 = _
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · simp [hj,plaquette]
    simp only [front_chord _ _ hj]
  by_cases hj : j = 0
  · subst j
    simp only [Plaquettes.reverse _ _ i 0,front_chord _ _ hi]
  simp only [across _ _ hi hj]
  exact Equiv.sum_comp (Equiv.addRight (unitStep (N:=N) 0)) (fun x => chord (plaquette V x i j)^2)

end ChargeLimit.JointLaw
