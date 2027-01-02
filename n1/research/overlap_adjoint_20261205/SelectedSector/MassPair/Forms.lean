import RelativeWord.Maximum

/-! Derive the exact squared Pfaffian from the binomial congruence, then continue at zero mass, including the singular strata. -/
namespace XuGap.MassPair
noncomputable section
open scoped BigOperators

section
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open ActualU2PfaffianBinomial ActualU2ChargeOrientation
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (m : ℝ) (hm : 0 < m) (u : m ≤ 1)
local notation "D" => overlap U
local notation "M" => massive U m

open Filter Topology

def root := binMatrix (((1-m:ℝ):ℂ) • (1-D))

def green := root U m * root U m

include g hm u in
theorem inverse : green U m * M = 1 := RelativeWord.inverse β U g m hm u

include g hm u in
theorem unit (even : Even n) : (root U m).det * vacuum U m = 1 := by
  have d : (orderedMatrix (root U m)).det = (root U m).det :=
    Matrix.det_reindex_self (slotOrder n) (root U m)
  rw [← d]
  exact RelativeWord.cancel β U g m hm u even

include g hm u in
theorem square (even : Even n) : (vacuum U m)^2 = (M).det := by
  have i := congrArg Matrix.det (inverse β U g m hm u)
  rw [green,Matrix.det_mul,Matrix.det_mul,Matrix.det_one] at i
  have z := unit β U g m hm u even
  have e := mul_ne_zero (left_ne_zero_of_mul_eq_one z) (left_ne_zero_of_mul_eq_one z)
  apply mul_left_cancel₀ e
  rw [i,← pow_two,← mul_pow,z,one_pow]

include g in
theorem square_zero (even : Even n) : (vacuum U masslessTuning)^2 = (D).det := by
  have a := (vacuum_mass_continuous U).pow 2
  have b : Continuous (fun m : ℝ => (massive U m).det) := by
    apply Continuous.matrix_det
    unfold massive
    fun_prop
  rw [← massive_zero]
  refine tendsto_nhds_unique
    ((a.continuousWithinAt (s:=Set.Ioi (0:ℝ)) (x:=0)).congr' ?_)
    (b.continuousWithinAt (s:=Set.Ioi (0:ℝ)) (x:=0))
  filter_upwards [Ioc_mem_nhdsGT (zero_lt_one : (0:ℝ)<1)] with m e
  exact square β U g m e.1 e.2 even

end

/-! Matrix functions of the same normal overlap commute with one another and the commuting bilinear forms multiply. -/
section
open ActualFiniteSU2OverlapU01 ActualU2GWAlgebra ActualU2AdmittedSkew ActualU2VacuumSign
open ActualU2PfaffianBinomial ActualU2ChargeOrientation
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (g : gaugeDensity β U ≠ 0)
    (m : ℝ) (hm : 0 < m) (u : m ≤ 1)
local notation "D" => overlap U
local notation "M" => massive U m
variable {A B : Op n}

structure Form (A : Op n) : Prop where
  central : ∀ Y : Op n, Commute Y D → Commute Y A
  charge : Aᵀ * ActualFiniteSU2OverlapU01.charge = ActualFiniteSU2OverlapU01.charge * A

theorem commute (a : Form U A) (b : Form U B) : Commute A B :=
  b.central A (a.central D (Commute.refl _)).symm

theorem product (a : Form U A) (b : Form U B) : Form U (A*B) := by
  refine ⟨fun Y d => (a.central Y d).mul_right (b.central Y d),?_⟩
  rw [Matrix.transpose_mul,mul_assoc,a.charge,← mul_assoc,b.charge,mul_assoc,
    (commute U a b).symm.eq]

include g in
theorem adjoint (a : Form U A) (b : Form U B) : Commute (star A) B := by
  have e : Commute (star D) D := actual_overlap_normal β U g
  exact b.central _ (a.central _ e).symm.star_left

include g in
theorem dirac : Form U D := ⟨fun _ d => d,actual_overlap_charge_bilinear β U g⟩

include g in
theorem massive_form : Form U M := by
  refine ⟨fun Y d => ?_,actual_massive_charge_bilinear β U g m⟩
  exact ((Commute.one_right Y).smul_right (m:ℂ)).add_right (d.smul_right _)

include g hm u in
theorem root_form : Form U (root U m) :=
  ⟨fun Y d => RelativeWord.lift β U g m hm u Y d,
   binMatrix_bilinear charge _ (RelativeWord.small β U g m hm u)
     (RelativeWord.charge_form β U g m)⟩

include g hm u in
theorem green_form : Form U (green U m) :=
  product U (root_form β U g m hm u) (root_form β U g m hm u)

end

end
end XuGap.MassPair
#print axioms XuGap.MassPair.root
#print axioms XuGap.MassPair.green
#print axioms XuGap.MassPair.inverse
#print axioms XuGap.MassPair.unit
#print axioms XuGap.MassPair.square
#print axioms XuGap.MassPair.square_zero
#print axioms XuGap.MassPair.Form
#print axioms XuGap.MassPair.commute
#print axioms XuGap.MassPair.product
#print axioms XuGap.MassPair.adjoint
#print axioms XuGap.MassPair.dirac
#print axioms XuGap.MassPair.massive_form
#print axioms XuGap.MassPair.root_form
#print axioms XuGap.MassPair.green_form
