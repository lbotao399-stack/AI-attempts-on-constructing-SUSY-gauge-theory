import ExactContacts.Spin
import ExactContacts.KernelSymmetry
import SectorGap.JetChoice

/-! # Rotation of the two legs of a contraction -/

noncomputable section
open scoped Matrix
open LatticeGap XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
  SectorGap.LocalOrder Recon.Quarter
namespace ExactContacts

theorem spin_intertwine (ρ σ : Fin 4) :
    (spinT ρ σ)ᵀ * chargeSpin = chargeSpin * star (spinT ρ σ) := by
  rw [spinT,Matrix.transpose_smul,Matrix.transpose_sub,Matrix.transpose_one,Matrix.transpose_mul,
    star_smul,star_sub,star_one,star_mul,gamma_star,gamma_star,smul_mul_assoc,mul_smul_comm,
    sub_mul,one_mul,mul_sub,mul_one,mul_assoc,charge_gamma,mul_neg,← mul_assoc,
    charge_gamma,neg_mul,neg_neg,mul_assoc]
  simp

theorem turned_charge {ρ σ : Fin 4} (h : ρ ≠ σ) :
    spinT ρ σ * chargeSpin * (spinT ρ σ)ᵀ = chargeSpin := by
  have t : chargeSpin * (spinT ρ σ)ᵀ = star (spinT ρ σ) * chargeSpin := by
    have p := congrArg (fun M => chargeSpin * M * chargeSpin) (spin_intertwine ρ σ)
    dsimp at p
    rw [mul_assoc, mul_assoc, charge_square, mul_neg, mul_one, mul_neg,
        ← mul_assoc chargeSpin chargeSpin, charge_square,neg_mul,one_mul,neg_mul] at p
    exact neg_inj.mp p
  rw [mul_assoc,t,← mul_assoc,Jets.spin_adj h,one_mul]

theorem turned_spin {ρ σ : Fin 4} (h : ρ ≠ σ) (α β : Fin 4) :
    (∑ j, spinT ρ σ β j * ∑ i, spinT ρ σ α i * chargeSpin i j) = chargeSpin α β := by
  have e := congrArg (fun A : Matrix (Fin 4) (Fin 4) ℂ => A α β) (turned_charge h)
  simpa only [Matrix.mul_apply,Matrix.transpose_apply,mul_comm] using e

theorem permute_kernel (e : Equiv.Perm (Fin 4)) (d f : Blocks.Dirs) :
    Blocks.kernel (d.map e) (f.map e) = Blocks.kernel d f := by
  have a := Jets.permuted e (List.Perm.refl Blocks.axes)
  have c := (a.map fun μ => Blocks.block ((d.map e).count μ) ((f.map e).count μ)).prod_eq
  simp only [List.map_map, Function.comp_def, List.count_map_of_injective _ e e.injective] at c
  exact c.symm

end ExactContacts
