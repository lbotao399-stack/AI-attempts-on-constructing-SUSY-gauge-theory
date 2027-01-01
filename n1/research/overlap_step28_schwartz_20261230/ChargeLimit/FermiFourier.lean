import ChargeLimit.FermiPairs

/-! The full orthogonal basis of site, spin and adjoint color. -/
noncomputable section
open Paper MeasureTheory Set Filter Metric
open scoped Topology Classical Matrix.Norms.L2Operator ENNReal
namespace ChargeLimit.Propagator

open Matrix
open Dispersion (Phase Momentum Unitary Anti wave angle phase scalar symbol Joint)
variable {N : ℕ+} {cut : Lattice N} {k l : Lattice N} {z : Phase} {i : Fin 4}

open Dispersion (plane)
variable {u : Component N → ℂ} {A : FieldOp N} {p q : Component N}

def fourier (cut : Lattice N) : FieldOp N :=
  fun p q => if p.2 = q.2 then wave cut (frequency q.1) p.1 else 0

lemma column (cut : Lattice N) (q : Component N) :
    Joint cut (frequency q.1) ((fourier cut).col q) := by
  have he : (fourier cut).col q =
      plane cut (frequency q.1) (fun a s => if (s,a) = q.2 then 1 else 0) := by
    funext ⟨x,s,a⟩
    simp [Matrix.col,fourier,plane]
  rw [he]
  exact (anti _).joint _ _

lemma columns (cut : Lattice N) : star (fourier cut) * fourier cut = (N.val:ℂ)^4 • 1 := by
  ext ⟨k,a⟩ ⟨l,b⟩
  rw [Matrix.mul_apply,Fintype.sum_prod_type,Matrix.star_eq_conjTranspose,Matrix.smul_apply,
    Matrix.one_apply]
  simp only [Matrix.conjTranspose_apply,fourier,apply_ite star,star_zero,ite_mul,zero_mul,
    Finset.sum_ite_eq',Finset.mem_univ,if_true,Prod.mk.injEq]
  by_cases h : a = b
  · subst b
    simpa only [pairing,if_true,and_true,smul_eq_mul,mul_ite,mul_one,mul_zero]
      using orthogonal cut k l
  simp [h]

theorem complete (cut : Lattice N) : fourier cut * star (fourier cut) = (N.val:ℂ)^4 • 1 := by
  have hn : (N.val:ℂ)^4 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr N.pos.ne')
  have he : ((N.val:ℂ)^4)⁻¹ • star (fourier cut) * fourier cut = 1 := by
    rw [smul_mul_assoc,columns,inv_smul_smul₀ hn]
  rw [mul_eq_one_comm,mul_smul_comm] at he
  exact (inv_smul_eq_iff₀ hn).mp he

end ChargeLimit.Propagator
