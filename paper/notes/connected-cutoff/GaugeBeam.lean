import Beam
import YM.CF.Skye.Snap
import YM.RG.Block

/-! # Marked vector transfer through a normalized gauge kernel

The index set can be the forests of the block step. Its chosen joint
background may depend on the forest and on both integration variables.
Only the exchange of vector integrals needs joint integrability. -/
set_option synthInstance.maxSize 8000
set_option maxRecDepth 6000
namespace Paper.Occupied
open YM YM.CF YM.Lattice YM.Wilson NormedSpace MeasureTheory
open YM.CF.Lat YM.CF.Cube YM.CF.SU YM.CF.Fock YM.CF.Dial YM.CF.Phase
open YM.CF.Tulip YM.CF.Rush YM.CF.Peaks YM.CF.Paige YM.CF.Brace YM.CF.Spire
open YM.CF.Scroll YM.CF.Drapes YM.CF.Fir YM.CF.Tenant YM.CF.Skye
open scoped Matrix.Norms.L2Operator Matrix InnerProductSpace
noncomputable section
attribute [local instance] opCStarAlgebra
variable {N a b B L : Side} {j : ℕ}
variable {o : Odd L.val} {Y : Pricing j L o (Vault.Thread j)} {δ : ℝ}

abbrev integrationLaw (N : Side) := (prior SU.group (More N)).prod (depot N)

def contraction (N : Side) : Wave (Single N) →L[ℝ] ℂ :=
  (innerSL ℂ (mateK N)).restrictScalars ℝ

variable (P : Grasp Y B δ) (G : Ratio (CSide a B) (CSide b B))
variable (T : RG.StepData (More (CSide a B)) (More (CSide b B))) (β : ℝ)
variable (M : Tulip.Male) (Q : Op Slot)
variable {ι : Type*} [Fintype ι] [Nonempty ι]
variable (X : ι → Orbit (CSide a B) → Orbit (CSide b B) → nomA a b B)
variable (v : Orbit (CSide b B) → Wave (Single (CSide b B)))

def transfer (j : ℕ) (s : Orbit (CSide a B)) (u : Orbit (CSide b B)) :
    Wave (Single (CSide a B)) :=
  let W := exp (-(Tap.plankP (CSide a B) Q))
  let q := mateK (CSide a B)
  (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, T.density β u.1 s.1 •
    ((skyGlow q W q)⁻¹ • acts (quant W)
      (fire (Vault.Thread j) G M (unionP (X i s u)) (cartsL (switchG G).symm (v u))))

variable (h : G.count = L) (k : P.roundZ ≤ (CSide a B).val)
variable (g : ∀ i s u, JointB G (X i s u) δ) (hd : 0 < δ)
include h k g hd

theorem transfer_contraction (s : Orbit (CSide a B)) (u : Orbit (CSide b B)) :
    contraction (CSide a B) (transfer G T β M Q X v j s u) =
      T.density β u.1 s.1 • contraction (CSide b B) (v u) := by
  let W := exp (-(Tap.plankP (CSide a B) Q))
  let q := mateK (CSide a B)
  have e (i : ι) : contraction (CSide a B) ((skyGlow q W q)⁻¹ • acts (quant W)
      (fire (Vault.Thread j) G M (unionP (X i s u)) (cartsL (switchG G).symm (v u)))) =
      contraction (CSide b B) (v u) :=
    step_beam P G h k _ (g i s u) hd M Q (v u)
  dsimp only [W,q] at e
  unfold transfer
  simp only [map_smul,map_sum,e,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    Complex.real_smul,Complex.ofReal_inv,Complex.ofReal_natCast]
  rw [← mul_assoc,inv_mul_cancel₀,one_mul]
  exact_mod_cast Fintype.card_ne_zero

variable (hp : T.IsKernel β SU.group)
include hp

theorem transfer_mass (u : Orbit (CSide b B)) :
    (∫ s, contraction (CSide a B) (transfer G T β M Q X v j s u)
      ∂integrationLaw (CSide a B)) = contraction (CSide b B) (v u) := by
  simp_rw [transfer_contraction P G T β M Q X v h k g hd]
  rw [integral_smul_const,integrationLaw,integral_prod]
  · simp only [integral_const,probReal_univ,one_smul,hp.total]
  exact (hp.integrable u.1).comp_fst _

theorem transfer_integral
    (hf : Integrable (fun z : Orbit (CSide a B) × Orbit (CSide b B) =>
      transfer G T β M Q X v j z.1 z.2)
      ((integrationLaw (CSide a B)).prod (integrationLaw (CSide b B)))) :
    (∫ s, contraction (CSide a B)
      (∫ u, transfer G T β M Q X v j s u ∂integrationLaw (CSide b B))
      ∂integrationLaw (CSide a B)) =
    ∫ u, contraction (CSide b B) (v u) ∂integrationLaw (CSide b B) := by
  let K := contraction (CSide a B)
  have d := K.integrable_comp hf
  rw [K.integral_comp_comm hf.integral_prod_left,← integral_prod _ hf,
    ← K.integral_comp_comm hf,integral_prod_symm _ d]
  exact integral_congr_ae (Filter.Eventually.of_forall (transfer_mass P G T β M Q X v h k g hd hp))

end
end Paper.Occupied
