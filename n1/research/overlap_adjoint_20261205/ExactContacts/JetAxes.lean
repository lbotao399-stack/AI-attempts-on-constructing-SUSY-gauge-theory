import ExactContacts.Invariant
import TotalJets.Derivatives

/-!
# Total derivatives on the original classical quotient

A chiral transformation does not move the derivative. A spatial
quarter turn moves it to the exchanged lattice axis and supplies
one signed factor, including for differentiated curvatures.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry LatticeCharacter Recon.Quarter TotalJets
namespace ExactContacts.Jet

theorem q_der (ρ σ μ : Fin 4) (p : Factor) :
    qFactor ρ σ (prolong μ p) = (dirSign σ μ : ℂ) •
      total (Equiv.swap ρ σ μ) (qFactor ρ σ p) := by
  obtain ⟨_ | _,i⟩ := p
  · simp only [prolong,Letter.der,qFactor,List.map_cons,sign_cons,map_smul,total_generator,
      smul_smul]
    ring_nf
  simp only [prolong,Letter.der,qFactor,List.map_cons,sign_cons,map_smul,map_sum,
    total_generator,smul_smul]

theorem total_plane (ρ σ μ : Fin 4) (P : Raw) :
    quarter ρ σ (total μ P) = (dirSign σ μ : ℂ) •
      total (Equiv.swap ρ σ μ) (quarter ρ σ P) := by
  induction P using FreeAlgebra.induction with
  | grade0 c => simp only [AlgHom.commutes,total,extend_scalar,map_zero,smul_zero]
  | grade1 p => rw [total_generator,quarter_ι,quarter_ι,q_der]
  | add P Q a b => rw [map_add,map_add,a,b,map_add,map_add,smul_add]
  | mul P Q a b =>
    rw [total_mul,map_add,map_mul,map_mul,a,b,map_mul,total_mul,smul_add,
      smul_mul_assoc,mul_smul_comm]

theorem total_phase (μ : Fin 4) (P : Raw) :
    rawQuarter (total μ P) = total μ (rawQuarter P) := by
  induction P using FreeAlgebra.induction with
  | grade0 c => simp only [AlgHom.commutes,total,extend_scalar,map_zero]
  | grade1 p =>
    rw [total_generator,rawQuarter_gen,rawQuarter_gen,map_smul,total_generator]
    obtain ⟨_ | _,i⟩ := p <;> rfl
  | add P Q a b => rw [map_add,map_add,a,b,map_add,map_add]
  | mul P Q a b => rw [total_mul,map_add,map_mul,map_mul,a,b,map_mul,total_mul]

def axis (ρ σ μ : Fin 4) := Equiv.swap ρ σ (μ-1) + 1

theorem D_plane (ρ σ μ : Fin 4) (V : Label) :
    lquarter ρ σ (D μ V) = (dirSign σ (μ-1) : ℂ) • D (axis ρ σ μ) (lquarter ρ σ V) := by
  obtain ⟨n,P,h,rfl⟩ := label_rep V
  apply Subtype.ext
  unfold D axis
  rw [lquarter_mk _ _ _ _ (deriv_rep _ h rfl),total_plane,map_smul,add_sub_cancel_right]
  exact congrArg ((dirSign σ (μ-1) : ℂ) • ·)
    (deriv_rep _ (quarter_dim _ _ h) (lquarter_mk ρ σ _ _ rfl)).symm

theorem D_phase (μ : Fin 4) (V : Label) :
    lQuarter (D μ V) = D μ (lQuarter V) := by
  obtain ⟨n,P,h,rfl⟩ := label_rep V
  apply Subtype.ext
  unfold D
  rw [lQuarter_mk _ _ (deriv_rep _ h rfl),total_phase]
  exact (deriv_rep _ (rawQuarter_dim h) (lQuarter_mk _ _ rfl)).symm

end ExactContacts.Jet
