import ChargeLimit.FermiRows

/-! Color selection and free covariance conditions used in trace estimates. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Propagator

open Matrix
open Dispersion (Phase Momentum Unitary Anti wave angle phase scalar symbol Joint)
variable {N : ℕ+} {cut : Lattice N} {k l : Lattice N} {z : Phase} {i : Fin 4}

open Dispersion (plane)
variable {u : Component N → ℂ} {A : FieldOp N} {p q : Component N}

variable {B C X Y : FieldOp N}

def Clean (A : FieldOp N) := ∀ p q : Component N, p.2.2 ≠ q.2.2 → A p q = 0

lemma Clean.one : Clean (1 : FieldOp N) := by
  intro p q h
  rw [Matrix.one_apply,if_neg]
  exact fun e => h (congrArg (fun i : Component N => i.2.2) e)

lemma Clean.add (ha : Clean A) (hb : Clean B) : Clean (A+B) := by
  intro p q h
  rw [Matrix.add_apply,ha p q h,hb p q h,add_zero]

lemma Clean.scale (ha : Clean A) (z : ℂ) : Clean (z • A) := by
  intro p q h
  rw [Matrix.smul_apply,ha p q h,smul_zero]

lemma Clean.star (ha : Clean A) : Clean (Star.star A) := by
  intro p q h
  rw [Matrix.star_eq_conjTranspose,Matrix.conjTranspose_apply,ha q p h.symm,star_zero]

lemma Clean.mul (ha : Clean A) (hb : Clean B) : Clean (A * B) := by
  intro p q h
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases k : p.2.2 = r.2.2
  · rw [hb r q (by rwa [← k]),mul_zero]
  rw [ha p r k,zero_mul]

lemma Clean.spin (S : Dispersion.Spin) : Clean (onSpin (N:=N) S) := by
  intro p q h
  simp [onSpin,Matrix.one_apply,h]

lemma Clean.fourier (cut : Lattice N) : Clean (fourier cut) := by
  intro p q h
  exact if_neg (fun e => h (congrArg Prod.snd e))

structure Free (cut : Lattice N) (A : FieldOp N) : Prop where
  color : Clean A
  covariance : Commute (green cut * star (green cut)) A

lemma Free.one (cut : Lattice N) : Free cut 1 := ⟨Clean.one,Commute.one_right _⟩

lemma Free.add (ha : Free cut A) (hb : Free cut B) : Free cut (A+B) :=
  ⟨ha.color.add hb.color,ha.covariance.add_right hb.covariance⟩

lemma Free.scale (ha : Free cut A) (z : ℂ) : Free cut (z • A) :=
  ⟨ha.color.scale z,ha.covariance.smul_right z⟩

lemma Free.mul (ha : Free cut A) (hb : Free cut B) : Free cut (A*B) :=
  ⟨ha.color.mul hb.color,ha.covariance.mul_right hb.covariance⟩

end ChargeLimit.Propagator
