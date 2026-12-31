import SectorGap.DipolePanel

/-!
# Recover the entire algebraic current representation

The last weight argument is adapted from ChargeSquare.spin_from_rotations
(#2414, Rotation.lean, using Recon.Compose.QuarterSpin). Here only
three explicit tests on the current, in the reconstructed mixture, are
used to generate the two complex rotation groups.
-/

noncomputable section
open scoped Kronecker
open Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes
open LatticeDag.NameList Recon.Quarter
namespace SectorGap.Dipole

def component (T : Theory) (i : Index) : T.L := T.bi (fun μ => T.J μ i.2.2) i.1 i.2.1

def matchesAt (T : Theory) (g : SL2 × SL2) : Prop :=
  ∀ i, T.rot g (component T i) = ∑ j, mat g i j • component T j

theorem three_planes {ι : Type} [Fintype ι] [DecidableEq ι]
    (T : Theory) (ro : LabelRotations T) (f : ChargeSquare.RotationData T)
    (a : SL2 × SL2 → Matrix ι ι ℂ) (one : a 1 = 1) (mul : ∀ g h, a (g*h) = a h * a g)
    (v : ι → T.L) (dim : ∀ i, v i ∈ T.dim 7) (l r : ι → ℤ)
    (low : ∀ i, |l i| + |r i| ≤ 3)
    (diag : ∀ (z w : ℂˣ) (i : ι), ∑ j, a (Sl2.dg z, Sl2.dg w) i j • v j =
      ((z ^ l i * w ^ r i : ℂˣ) : ℂ) • v i)
    (h : ∀ p i, T.rot (planes p) (v i) = ∑ j, a (planes p) i j • v j) :
    ∀ g i, T.rot g (v i) = ∑ j, a g i j • v j := by
  let S := acts T.rot a one mul v
  have ma : planes 0 ∈ S := h 0
  have mb : planes 1 ∈ S := h 1
  rw [lift_a plane_a] at ma
  rw [lift_b plane_b] at mb
  have torus (z w) : (Sl2.dg z, Sl2.dg w) ∈ S := fun i => by
    rw [diag]
    refine ChargeSquare.weight_of_rotation f ro (dim i) (low i) ?_ ?_ z w
    · rw [ma i,diag,_root_.zpow_add]
    · rw [mb i,diag,_root_.zpow_sub,_root_.inv_zpow]
  exact gen_top (S := S) torus (lift_c plane_c).1 (lift_c plane_c).2 (h 2)

theorem generate (T : Theory) (ro : LabelRotations T) (f : ChargeSquare.RotationData T)
    (dim : ∀ μ γ, T.J μ γ ∈ T.dim 7) (h : ∀ j, matchesAt T (planes j)) :
    ∀ g, matchesAt T g := by
  refine three_planes T ro f mat mat_one mat_mul (component T)
    (fun i => LatticeDag.Charges.bi_mem _ (fun μ => dim μ _) _ _)
    (fun i => sgn i.1 + sgn i.2.2) (fun i => sgn i.2.1) ?_ ?_ h
  · rintro ⟨b,b',γ⟩
    fin_cases b <;> fin_cases b' <;> fin_cases γ <;> simp [sgn]
  intro z w i
  simp only [mat_dg, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem formula (T : Theory) (g : SL2 × SL2) :
    matchesAt T g ↔ ∀ γ b b',
      T.rot g (T.bi (fun μ => T.J μ γ) b b') =
        ∑ c, ∑ c', ∑ γ', ((g.1⁻¹).1 b c * (g.2⁻¹).1 b' c' * (g.1⁻¹).1 γ γ') •
          T.bi (fun μ => T.J μ γ') c c' := by
  constructor
  · intro h γ b b'
    simpa only [component, Fintype.sum_prod_type, mat, Matrix.kronecker_apply, mul_assoc]
      using h (b,b',γ)
  · rintro h ⟨b,b',γ⟩
    simpa only [component, Fintype.sum_prod_type, mat, Matrix.kronecker_apply, mul_assoc]
      using h γ b b'

end SectorGap.Dipole

#print axioms SectorGap.Dipole.three_planes
#print axioms SectorGap.Dipole.generate
#print axioms SectorGap.Dipole.formula
