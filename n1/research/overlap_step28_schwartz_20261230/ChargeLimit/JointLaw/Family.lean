import ChargeLimit.JointLaw.Positive

/-! The same scalar matrix acts on all source labels. No plane-dependent orthogonalization or measured vacuum enters. -/
noncomputable section
open Paper hiding deriv
open MeasureTheory Set Filter Metric
open scoped ContDiff InnerProductSpace Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.JointLaw

open Haar (Face)
open Matrix
open Plaquette (Mode chiralize canonical)
open Plaquettes (Path critical)
open scoped SchwartzMap
variable {R : ℝ} {N : ℕ+} {c : SU2 → ℝ} {L : Ordered.Regulators}
  {A B : Matrix Face Face ℝ} {p q : Face}
variable {n : ℕ → ℕ+} {a β : ℕ → ℝ}

open Ordered

def family (n : ℕ → ℕ+) (a β : ℕ → ℝ) (c : SU2 → ℝ) : Regulators :=
  ⟨c,n,a,β,fun r => critical a β r • (1:Finite.MatrixZ)⟩

def signal (n : ℕ → ℕ+) (a β : ℕ → ℝ) (c : SU2 → ℝ) (s : Bool) :=
  Plaquette.correlations (family n a β c) (canonical s)

lemma scalar_factor {r : ℕ} (ha : 0 < a r) (hb : 0 ≤ β r) :
    (critical a β r)^2 * (a r:ℂ)^4 = (β r:ℂ) := by
  unfold critical
  norm_cast
  rw [div_pow,Real.sq_sqrt hb]
  field_simp

lemma sample {r : ℕ} (hc : IsCutoff c) (hw : Finite.IndexWindow (n r) c)
    (ha : 0 < a r) (hb : 0 ≤ β r) (s : Bool) (i j : Mode) (f : 𝓢(Points 2,ℂ)) :
    signal n a β c s r i j f = chiralize s (blocks n β c r) i j *
      Cubes.quadrature (n r) (a r) (Cubes.diagonal f) := by
  change latticeCorrelation (N:=n r) (a r) (β r) c (critical a β r • (1:Finite.MatrixZ))
    (Plaquette.labels i.1 j.1 (Plaquette.spin s i.2) (Plaquette.spin s j.2)) f = _
  rw [Plaquette.scaled hc hw (Plaquette.same_spin s i.2 j.2),Plaquette.response,
    Matrix.of_apply,scalar_factor ha hb,Plaquette.chiralize_apply,blocks,normalized,
    Matrix.smul_apply,smul_eq_mul,Complex.ofReal_mul]
  rfl

lemma exact (h : Path atTop n a β c R) (s : Bool) (i j : Mode) :
    Contact.Exact atTop n a (fun r => signal n a β c s r i j)
      (fun r => chiralize s (blocks n β c r) i j) := by
  filter_upwards [h.window,h.pos,h.coupling.eventually (eventually_ge_atTop 0)]
    with r hw ha hb
  exact sample h.cutoff hw ha hb s i j

end ChargeLimit.JointLaw
