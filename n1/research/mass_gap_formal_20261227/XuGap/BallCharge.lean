import XuGap.GraphLocality

/-!
# Hermitian null charges on the core and at the external band
-/
noncomputable section
open MeasureTheory Real Filter Topology
open scoped ComplexConjugate SchwartzMap FourierTransform ContDiff ENat InnerProductSpace
namespace XuGap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {N S : Module.End ℂ D} {Γ Q A B : Module.End ℂ D} {G : Superalgebra D}
    {P : ℝ → H →L[ℂ] H} {e : ℝ} {z : ℂ}

def realCharge {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f g : Fin 2 → V) (z : ℂ) : V :=
  (f 0 + z • f 1) + (g 0 + conj z • g 1)

def Superalgebra.realQ (G : Superalgebra D) (z : ℂ) := realCharge G.Q G.bar z

theorem Superalgebra.real_hermitian (G : Superalgebra D) (z : ℂ) : HermitianCore (G.realQ z) := by
  intro x y
  simp only [realQ,realCharge,LinearMap.add_apply,LinearMap.smul_apply,inner_add_left,
    inner_add_right,inner_smul_left,inner_smul_right,starRingEnd_self_apply,G.adj,G.adj_bar]
  abel

theorem realCharge_norm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    (f g : Fin 2 → V) (hz : ‖z‖ ≤ 1) {L : ℝ} (k : ∀ i, ‖f i‖ ≤ L ∧ ‖g i‖ ≤ L) :
    ‖realCharge f g z‖ ≤ 4 * L := by
  unfold realCharge
  refine (norm_add_le _ _).trans ?_
  have a : ‖z • f 1‖ ≤ L :=
    (norm_smul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _) hz).trans (k 1).1)
  have b : ‖conj z • g 1‖ ≤ L := by
    rw [norm_smul,RCLike.norm_conj]
    exact (mul_le_of_le_one_left (norm_nonneg _) hz).trans (k 1).2
  linarith [(k 0).1,(k 0).2,norm_add_le (f 0) (z • f 1),
    norm_add_le (g 0) (conj z • g 1)]

theorem Superalgebra.energy_norm (G : Superalgebra D) (x : D) :
    ‖G.P 0 x‖ ≤ ‖(1+G.P 0) x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [LinearMap.add_apply,Module.End.one_apply,norm_add_sq (𝕜 := ℂ)]
  have h : 0 ≤ RCLike.re ⟪x,G.P 0 x⟫_ℂ := G.positive x
  linarith [sq_nonneg ‖x‖]

theorem Superalgebra.real_control (G : Superalgebra D) (a : PowerCore (1+G.P 0))
    (hz : ‖z‖ ≤ 1) (x : D) : ‖G.realQ z x‖ ≤ 8 * ‖(1+G.P 0) x‖ := by
  let L := ‖(1+G.P 0) x‖
  have h : (⟪x,G.P 0 x⟫_ℂ).re ≤ L^2 := by
    rw [sq]
    exact (Complex.re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul (a.grows x) (G.energy_norm x) (norm_nonneg _) (norm_nonneg _)))
  have k (i : Fin 2) : ‖G.Q i x‖ ≤ 2*L ∧ ‖G.bar i x‖ ≤ 2*L := by
    have l : 0 ≤ L := norm_nonneg _
    constructor <;> nlinarith [G.component x i,sq_nonneg ‖G.Q i x‖,sq_nonneg ‖G.bar i x‖]
  exact (realCharge_norm (fun i => G.Q i x) (fun i => G.bar i x) hz k).trans_eq
    (by change 4*(2*L) = 8*L; ring)

def Superalgebra.realCut (G : Superalgebra D) (r : EnergyCut (G.P 0) P)
    (he : 0 ≤ e) (z : ℂ) := realCharge (G.cutQ r he) (G.cutBar r he) z

theorem Superalgebra.real_cut_bound (G : Superalgebra D) (r : EnergyCut (G.P 0) P)
    (he : 0 ≤ e) (hz : ‖z‖ ≤ 1) : ‖G.realCut r he z‖ ≤ 8 * √e := by
  exact (realCharge_norm _ _ hz (G.op_norm r he)).trans_eq (by ring)

theorem Superalgebra.real_cut_core (G : Superalgebra D) (r : EnergyCut (G.P 0) P)
    (he : 0 ≤ e) (z : ℂ) (x : H) : G.realCut r he z x = G.realQ z (r.core he x) := rfl

#print axioms XuGap.Superalgebra.real_hermitian
#print axioms XuGap.realCharge_norm
#print axioms XuGap.Superalgebra.energy_norm
#print axioms XuGap.Superalgebra.real_control
#print axioms XuGap.Superalgebra.real_cut_bound
#print axioms XuGap.Superalgebra.real_cut_core

end XuGap
