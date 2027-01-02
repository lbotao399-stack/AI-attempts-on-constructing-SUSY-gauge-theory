import ChiralQuartet.Density

/-! For distinct site and color labels, subtract the contact from each complete plus pair. The remaining coefficient has only the four-kernel support, including the exact charge orientation. -/
namespace XuGap.ChiralQuartet
noncomputable section
open scoped BigOperators

section
open Matrix ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (hβ : 0 ≤ β)
local notation "D" => overlap U
local notation "P" => PairedCells.cell U id 0
local notation "C" => charge (n:=n)
local notation "R" => cfc (fun x : ℝ => x⁻¹) (star (overlap U) * overlap U)
local notation "L" => R * star D * star C
local notation "V" => vacuum U masslessTuning
local notation "W" => fieldWord U masslessTuning 4
local notation "p" => MassPolynomial.pf U
variable (f g h k : Slot n → ℂ)
open scoped ComplexConjugate
open WeylMaximum (weyl)
open ActualU2GWAlgebra ActualU2AdmittedSkew
local notation "J" => Site n × Fin 3
variable (i j : Site n × Fin 3)
local notation "A" => P * star C
local notation "u" => unitRow
local notation "s" => slot
local notation "F" => fun (x : Site n × Fin 3) => unitRow x 1
local notation "G" => fun (x : Site n × Fin 3) => unitRow x 0
local notation "ρ" => KernelOrder.density β U 2
local notation "Z" => ModeProduct.density β U 0
local notation "λ₀" => gaugeDensity β U

def observed :=
  W ![F i,G i,F j,G j] - fieldWord U masslessTuning 2 ![F i,G i] -
    fieldWord U masslessTuning 2 ![F j,G j] + V

include lo even hβ

theorem pair : (λ₀:ℂ) * fieldWord U masslessTuning 2 ![F i,G i] = (Z:ℂ) := by
  by_cases a : λ₀ = 0
  · simp [ModeProduct.density,a]
  rw [AdjointIndex.weighted β U lo even hβ,vecMul_add,dotProduct_add,
    AdjointIndex.odd_zero β U a _ _ 0 (positive i 1 (Or.inr rfl)) (positive i 0 (Or.inl rfl)),
    top]
  simp [single]

omit hβ in
theorem vacuum_weight : (λ₀:ℂ) * V = (Z:ℂ) := by
  by_cases a : λ₀ = 0
  · simp [ModeProduct.density,a]
  rw [ModeProduct.density,ModeProduct.vacuum_zero β U a lo even,Complex.ofReal_mul,
    ← show V = ((V).re:ℂ) from MassPair.real β U a _]

theorem two_pairs :
    (λ₀:ℂ) * W ![F i,G i,F j,G j] =
      (Z:ℂ) * (if i = j then 0 else 1) + (ρ:ℂ) * (minor U i j:ℂ) := by
  rw [chiral β U lo even hβ _ _ _ _ 0 (positive i 1 (Or.inr rfl))
    (positive i 0 (Or.inl rfl)) (positive j 1 (Or.inr rfl)) (positive j 0 (Or.inl rfl)),wick]
  by_cases a : λ₀ = 0
  · have hρ : ρ = 0 := by simp [KernelOrder.density,MassPolynomial.density,a]
    rw [hρ,Complex.ofReal_zero,zero_mul,zero_mul]
  rw [kernel β U a]

theorem distinct (a : i ≠ j) :
    (λ₀:ℂ) * observed U i j = ((ρ * minor U i j:ℝ):ℂ) := by
  rw [observed,mul_add,mul_sub,mul_sub,two_pairs β U lo even hβ,if_neg a,
    pair β U lo even hβ,pair β U lo even hβ,vacuum_weight β U lo even,
    Complex.ofReal_mul]
  ring

end

/-! Gram bound for a pair of orthogonal equal-length rows. The zero-length case is included. -/
section
open Matrix ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (hβ : 0 ≤ β)
local notation "D" => overlap U
local notation "P" => PairedCells.cell U id 0
local notation "C" => charge (n:=n)
local notation "R" => cfc (fun x : ℝ => x⁻¹) (star (overlap U) * overlap U)
local notation "L" => R * star D * star C
local notation "V" => vacuum U masslessTuning
local notation "W" => fieldWord U masslessTuning 4
local notation "p" => MassPolynomial.pf U
variable (f g h k : Slot n → ℂ)
open scoped ComplexConjugate
open WeylMaximum (weyl)
open ActualU2GWAlgebra ActualU2AdmittedSkew
local notation "J" => Site n × Fin 3
variable (i j : Site n × Fin 3)

open OrderedBound (length)
omit [NeZero n]

theorem reverse (a b : Slot n → ℂ) : star (a ⬝ᵥ star b) = b ⬝ᵥ star a := by
  exact (dotProduct_star b a).symm

theorem bessel (a b x : Slot n → ℂ) (d r : ℝ)
    (aa : a ⬝ᵥ star a = (d:ℂ)) (bb : b ⬝ᵥ star b = (d:ℂ))
    (xx : x ⬝ᵥ star x = (r:ℂ)) (ab : a ⬝ᵥ star b = 0) :
    ‖x ⬝ᵥ star a‖^2 + ‖x ⬝ᵥ star b‖^2 ≤ d*r := by
  have u : length a ^ 2 = d := Complex.ofReal_injective ((WeylMaximum.square a).symm.trans aa)
  have v : length b ^ 2 = d := Complex.ofReal_injective ((WeylMaximum.square b).symm.trans bb)
  rcases (sq_nonneg (length a)).eq_or_lt with t|t
  · have e := t.trans u
    have y : a = 0 := (WeylMaximum.zero a).mp (by nlinarith)
    have w : b = 0 := (WeylMaximum.zero b).mp (by nlinarith)
    simp [y,w,← e]
  have pos := t.trans_eq u
  have ba : b ⬝ᵥ star a = 0 := by rw [← reverse,ab,star_zero]
  let y := (d:ℂ) • x - (x ⬝ᵥ star a) • a - (x ⬝ᵥ star b) • b
  have key : length y ^ 2 = d * (d*r - (‖x ⬝ᵥ star a‖^2 + ‖x ⬝ᵥ star b‖^2)) := by
    apply Complex.ofReal_injective
    rw [← WeylMaximum.square y]
    unfold y
    simp only [star_sub,star_smul,sub_dotProduct,dotProduct_sub,smul_dotProduct,dotProduct_smul,
      smul_eq_mul,aa,bb,xx,ab,ba,← reverse x a,← reverse x b,Complex.ofReal_mul,
      Complex.ofReal_sub,Complex.ofReal_add,Complex.sq_norm,Complex.normSq_eq_conj_mul_self,
      Complex.star_def,Complex.conj_ofReal]
    ring
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right ((sq_nonneg _).trans_eq key) pos)

end

/-! Each supported plus-pair minor is nonnegative. Repeated pairs have zero minor and retain the negative contact from centering. -/
section
open Matrix ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (hβ : 0 ≤ β)
local notation "D" => overlap U
local notation "P" => PairedCells.cell U id 0
local notation "C" => charge (n:=n)
local notation "R" => cfc (fun x : ℝ => x⁻¹) (star (overlap U) * overlap U)
local notation "L" => R * star D * star C
local notation "V" => vacuum U masslessTuning
local notation "W" => fieldWord U masslessTuning 4
local notation "p" => MassPolynomial.pf U
variable (f g h k : Slot n → ℂ)
open scoped ComplexConjugate
open WeylMaximum (weyl)
open ActualU2GWAlgebra ActualU2AdmittedSkew
local notation "J" => Site n × Fin 3
variable (i j : Site n × Fin 3)
local notation "A" => P * star C
local notation "u" => unitRow
local notation "s" => slot
local notation "F" => fun (x : Site n × Fin 3) => unitRow x 1
local notation "G" => fun (x : Site n × Fin 3) => unitRow x 0
local notation "ρ" => KernelOrder.density β U 2
local notation "Z" => ModeProduct.density β U 0
local notation "λ₀" => gaugeDensity β U

theorem gram (a b : Slot n) :
    (P).row a ⬝ᵥ star ((P).row b) = P a b := by
  have t := congrArg (fun M : Op n => M a b) (PairedCells.projector U id 0)
  change (P * P) a b = _ at t
  rw [Matrix.mul_apply] at t
  refine Eq.trans ?_ t
  unfold dotProduct
  exact Finset.sum_congr rfl fun l _ => by
    change P a l * star (P b l) = _
    rw [← Matrix.star_apply,PairedCells.self_adjoint]

theorem diagonal_norm : diagonal U i = OrderedBound.length ((P).row (s i 0)) ^ 2 := by
  apply Complex.ofReal_injective
  rw [diagonal_cast,← WeylMaximum.square,gram]

theorem diagonal_nonnegative : 0 ≤ diagonal U i := by
  rw [diagonal_norm]
  exact sq_nonneg _

theorem diagonal_le : diagonal U i ≤ 1 := by
  have y := MeasurableMaximum.entry ((P).row (s i 0)) (s i 0)
  change ‖P (s i 0) (s i 0)‖ ≤ _ at y
  rw [← diagonal_cast,Complex.norm_of_nonneg (diagonal_nonnegative U i)] at y
  nlinarith [diagonal_norm U i]

theorem minor_le : minor U i j ≤ diagonal U i * diagonal U j :=
  sub_le_self _ (add_nonneg (sq_nonneg _) (sq_nonneg _))

include z

theorem nonnegative : 0 ≤ minor U i j := by
  have y := bessel ((P).row (s i 0)) ((P).row (s i 1)) ((P).row (s j 0))
    (diagonal U i) (diagonal U j) (by rw [gram,diagonal_cast])
    (by rw [gram,diagonal_cast,same β U z i i]) (by rw [gram,diagonal_cast])
    (by rw [gram,vanish β U z])
  rw [gram,gram] at y
  exact sub_nonneg.mpr y

theorem self : minor U i i = 0 := by
  unfold minor overlapSquare
  rw [vanish β U z i,← diagonal_cast,Complex.norm_of_nonneg (diagonal_nonnegative U i),
    norm_zero]
  ring

theorem symm : minor U i j = minor U j i := by
  unfold minor overlapSquare
  rw [mul_comm,← herm U (s i 0) (s j 0),RCLike.norm_conj,
    cross β U z j i,norm_neg]

end

/-! Exact centered pairs on the full gauge law. Distinct pairs have a nonnegative coefficient and a repeated pair gives the negative vacuum term. -/
section
open Matrix ActualFiniteSU2OverlapU01
open scoped Matrix Matrix.Norms.L2Operator
variable {n : ℕ} [NeZero n] (β : ℝ) (U : Config n) (z : gaugeDensity β U ≠ 0)
    (lo : 2 ≤ n) (even : Even n) (hβ : 0 ≤ β)
local notation "D" => overlap U
local notation "P" => PairedCells.cell U id 0
local notation "C" => charge (n:=n)
local notation "R" => cfc (fun x : ℝ => x⁻¹) (star (overlap U) * overlap U)
local notation "L" => R * star D * star C
local notation "V" => vacuum U masslessTuning
local notation "W" => fieldWord U masslessTuning 4
local notation "p" => MassPolynomial.pf U
variable (f g h k : Slot n → ℂ)
open scoped ComplexConjugate
open WeylMaximum (weyl)
open ActualU2GWAlgebra ActualU2AdmittedSkew
local notation "J" => Site n × Fin 3
variable (i j : Site n × Fin 3)
local notation "A" => P * star C
local notation "u" => unitRow
local notation "s" => slot
local notation "F" => fun (x : Site n × Fin 3) => unitRow x 1
local notation "G" => fun (x : Site n × Fin 3) => unitRow x 0
local notation "ρ" => KernelOrder.density β U 2
local notation "Z" => ModeProduct.density β U 0
local notation "λ₀" => gaugeDensity β U

include lo even hβ

theorem centered :
    (λ₀:ℂ) * observed U i j =
      ((ρ * minor U i j - if i = j then Z else 0 : ℝ):ℂ) := by
  by_cases d : i = j
  · subst j
    rw [observed,mul_add,mul_sub,mul_sub,two_pairs β U lo even hβ,if_pos rfl,
      pair β U lo even hβ,vacuum_weight β U lo even,if_pos rfl,Complex.ofReal_sub,Complex.ofReal_mul]
    ring
  rw [if_neg d,sub_zero,distinct β U lo even hβ i j d]

theorem repeat_pair : (λ₀:ℂ) * observed U i i = -(Z:ℂ) := by
  rw [centered β U lo even hβ,if_pos rfl]
  by_cases a : λ₀ = 0
  · simp [ModeProduct.density,KernelOrder.density,MassPolynomial.density,a]
  rw [self β U a,mul_zero,zero_sub,Complex.ofReal_neg]

theorem layer (d : i ≠ j) (a : KernelOrder.nullity U ≠ 4) :
    (λ₀:ℂ) * observed U i j = 0 := by
  rw [distinct β U lo even hβ i j d,KernelOrder.outside β U 2 a,zero_mul,Complex.ofReal_zero]

theorem bounds (d : i ≠ j) :
    0 ≤ ((λ₀:ℂ) * observed U i j).re ∧ ((λ₀:ℂ) * observed U i j).re ≤ ρ ∧
      ((λ₀:ℂ) * observed U i j).im = 0 := by
  by_cases a : λ₀ = 0
  · have b : ρ = 0 := by simp [KernelOrder.density,MassPolynomial.density,a]
    simp [a,b]
  rw [distinct β U lo even hβ i j d,Complex.ofReal_re,Complex.ofReal_im]
  have h := KernelOrder.nonnegative β U lo even 2
  refine ⟨mul_nonneg h (nonnegative β U a i j),mul_le_of_le_one_right h ?_,rfl⟩
  exact (minor_le U i j).trans (mul_le_one₀ (diagonal_le U i) (diagonal_nonnegative U j)
    (diagonal_le U j))

theorem hit (d : i ≠ j) :
    0 < ((λ₀:ℂ) * observed U i j).re ↔
    0 < λ₀ ∧ KernelOrder.nullity U = 4 ∧ 0 < minor U i j := by
  rw [distinct β U lo even hβ i j d,Complex.ofReal_re]
  by_cases a : λ₀ = 0
  · have b : ρ = 0 := by simp [KernelOrder.density,MassPolynomial.density,a]
    simp [a,b]
  by_cases b : KernelOrder.nullity U = 4
  · have g := KernelOrder.twice β U a lo even
    have h : 0 < (p).coeff 2 := by
      rw [show 2 = KernelOrder.orderAtZero U by omega]
      exact KernelOrder.positive β U a lo even
    have y : 0 < λ₀ := lt_of_le_of_ne (ActualU2GaugeMass.gauge_density_nonnegative β U) (Ne.symm a)
    rw [KernelOrder.equal β U 2 b,MassPolynomial.density,mul_pos_iff_of_pos_left (mul_pos y h)]
    simp [y,b]
  simp [KernelOrder.outside β U 2 b,b]

end

end
end XuGap.ChiralQuartet
#print axioms XuGap.ChiralQuartet.observed
#print axioms XuGap.ChiralQuartet.pair
#print axioms XuGap.ChiralQuartet.vacuum_weight
#print axioms XuGap.ChiralQuartet.two_pairs
#print axioms XuGap.ChiralQuartet.distinct
#print axioms XuGap.ChiralQuartet.reverse
#print axioms XuGap.ChiralQuartet.bessel
#print axioms XuGap.ChiralQuartet.gram
#print axioms XuGap.ChiralQuartet.diagonal_norm
#print axioms XuGap.ChiralQuartet.diagonal_nonnegative
#print axioms XuGap.ChiralQuartet.diagonal_le
#print axioms XuGap.ChiralQuartet.minor_le
#print axioms XuGap.ChiralQuartet.nonnegative
#print axioms XuGap.ChiralQuartet.self
#print axioms XuGap.ChiralQuartet.symm
#print axioms XuGap.ChiralQuartet.centered
#print axioms XuGap.ChiralQuartet.repeat_pair
#print axioms XuGap.ChiralQuartet.layer
#print axioms XuGap.ChiralQuartet.bounds
#print axioms XuGap.ChiralQuartet.hit
