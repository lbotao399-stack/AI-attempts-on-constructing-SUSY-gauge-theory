import ChargeSquare.Frame
import Recon.Compose.QuarterSpin

/-! Separate the use of Schedule symmetry, Theorem 3(c), from every other part of the short-distance frame. The last two proofs adapt Recon.Compose.QuarterSpin. -/

noncomputable section

open scoped Topology SchwartzMap ComplexConjugate InnerProductSpace
open GoT GoT.Theory LatticeGap LatticeDag

namespace ChargeSquare

open Complex Matrix GoT GoT.Theory GoT.WardLib LatticeGap LatticeGap.Xi LatticeDag LatticeDag.FieldNodes LatticeDag.Symmetry LatticeDag.Split LatticeDag.NameList LatticeDag.RingSplit
open LatticeDag.RingSplit.FreeModel (freeM rotA Low inc)
open scoped Kronecker

open Recon.Quarter
variable {P : Programme} {E : Euclid P}

/-- The representation isomorphism alone, with no scales, phase, charge or shell data. -/
def RotationData (T : Theory) : Prop :=
  ∀ N, ∃ e : T.dim N ≃ₗ[ℂ] freeM.X N,
    ∀ g (V W : T.dim N), (W : T.L) = T.rot g V → e W = freeM.rot N g (e V)

def RotationComparison (P : Programme) : Prop :=
  ∀ s : Selection P.R, EnergyZero (P.limit s).T → LabelRotations (P.limit s).T →
    RotationData (P.limit s).T

/-- When proving the original frame, first establish this comparison independently
of the same-chirality square. Only then may the square be used for later clauses. -/
theorem rotation_part (h : ShortDistanceFrame freeM P) : RotationComparison P := by
  intro s e r
  obtain ⟨_,f,_,_⟩ := h s e r
  exact f.same

theorem torus_part {T : Theory} (h : RotationData T) : Matches T := by
  intro n
  obtain ⟨e,w⟩ := h n
  exact ⟨e,w spinPoint⟩

/-- A vector of dimension at most `7/2` with the right eigenvalues of the two diagonal quarter turns is a weight vector. -/
theorem weight_of_rotation {T : Theory} (f : RotationData T) (ro : LabelRotations T) {V : T.L} (hV : V ∈ T.dim 7) {l r : ℤ} (hl : |l| + |r| ≤ 3)
    (ha : T.rot (Sl2.dg ζ⁻¹, Sl2.dg ζ⁻¹) V = ((ζ⁻¹ ^ (l + r) : ℂˣ) : ℂ) • V) (hb : T.rot (Sl2.dg ζ, Sl2.dg ζ⁻¹) V = ((ζ ^ (l - r) : ℂˣ) : ℂ) • V) (z w : ℂˣ) :
    T.rot (Sl2.dg z, Sl2.dg w) V = ((z ^ l * w ^ r : ℂˣ) : ℂ) • V := by
  obtain ⟨e, he⟩ := f 7
  let u : FreeModel.E 7 := e ⟨V, hV⟩
  have down {g : SL2 × SL2} {c : ℂ} (h : T.rot g V = c • V) : rotA g (inc 7 u) = c • inc 7 u := by
    have := he g ⟨V, hV⟩ (c • ⟨V, hV⟩) h.symm
    rw [map_smul] at this
    rw [← Recon.Free.inc_rot Recon.Free.grade Recon.Free.colour', ← map_smul]
    exact congrArg (inc 7) this.symm
  have k := weights (Recon.Free.inc_low u) hl (down ha) (down hb) z w
  have m := ro.rot_dim (Sl2.dg z, Sl2.dg w) _ _ hV
  have : e ⟨_, m⟩ = e (((z ^ l * w ^ r : ℂˣ) : ℂ) • ⟨V, hV⟩) := by
    rw [he _ ⟨V, hV⟩ ⟨_, m⟩ rfl, map_smul]
    refine Recon.Free.inc_inj (N := 7) ?_
    rw [map_smul]
    exact (Recon.Free.inc_rot Recon.Free.grade Recon.Free.colour' _ u).trans k
  exact congrArg Subtype.val (e.injective this)

/-- It suffices to know the rotation comparison before proving the shell estimates. -/
theorem spin_from_rotations (h : LatticeRotations E) (B : ∀ s, Built s.S (E.G s) (E.o s) (P.limit s)) {n : Names} (named : Named P n) (q : QuarterCurrent n)
    (dim : ∀ s, EnergyZero (P.limit s).T → ∀ μ γ, (P.limit s).T.J μ γ ∈ (P.limit s).T.dim 7) (fr : RotationComparison P) : CurrentSpinHalf P := by
  intro s e0
  let T := (P.limit s).T
  have f := fr s e0 (B s).rotations
  let v : Fin 2 × Fin 2 × Fin 2 → T.L := fun i => T.bi (fun μ => T.J μ i.2.2) i.1 i.2.1
  have sum3 (g : SL2 × SL2) (b b' γ) : ∑ j, mat g (b, b', γ) j • v j =
      ∑ c, ∑ c', ∑ γ', ((g.1⁻¹).1 b c * (g.2⁻¹).1 b' c' * (g.1⁻¹).1 γ γ') • T.bi (fun μ => T.J μ γ') c c' := by
    simp only [Fintype.sum_prod_type, mat, Matrix.kronecker_apply, v, mul_assoc]
  let S := acts T.rot mat mat_one mat_mul v
  have quarter (ρ σ : Fin 4) (hn : ρ ≠ σ) {κ} (l : IsLift ρ σ κ) : κ ∈ S := by
    rintro ⟨b, b', γ⟩
    rw [sum3]
    have r := congrArg (P.limit s).read (q ρ σ hn κ l γ b b')
    have m (V : Label) : (P.limit s).read (lquarter ρ σ V) = T.rot κ ((P.limit s).read V) := by
      refine Eq.trans ?_ ((B s).rot κ V).symm
      rw [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, (B s).ker]
      exact h.quarter s ρ σ hn κ l V
    simp only [map_sum, map_smul, m, (named s).J] at r
    simpa only [v, Theory.bi, map_sum, map_smul] using r
  obtain ⟨κa, la⟩ := exists_lift (show (3 : Fin 4) ≠ 2 by decide)
  obtain ⟨κb, lb⟩ := exists_lift (show (1 : Fin 4) ≠ 0 by decide)
  obtain ⟨κc, lc⟩ := exists_lift (show (3 : Fin 4) ≠ 0 by decide)
  have ma := quarter _ _ (by decide) la
  have mb := quarter _ _ (by decide) lb
  rw [lift_a la] at ma
  rw [lift_b lb] at mb
  have diag (z w : ℂˣ) (i) : ∑ j, mat (Sl2.dg z, Sl2.dg w) i j • v j = ((z ^ (sgn i.1 + sgn i.2.2) * w ^ sgn i.2.1 : ℂˣ) : ℂ) • v i := by
    simp only [mat_dg, ite_smul, zero_smul, Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have torus (z w) : (Sl2.dg z, Sl2.dg w) ∈ S := fun i => by
    rw [diag]
    refine weight_of_rotation f (B s).rotations (LatticeDag.Charges.bi_mem _ (fun μ => dim s e0 μ _) _ _) ?_ ?_ ?_ z w
    · obtain ⟨b, b', γ⟩ := i
      fin_cases b <;> fin_cases b' <;> fin_cases γ <;> simp [sgn]
    · rw [ma i, diag, _root_.zpow_add ζ⁻¹ (sgn i.1 + sgn i.2.2)]
    · rw [mb i, diag, _root_.zpow_sub, _root_.inv_zpow]
  have top := gen_top (S := S) torus (lift_c lc).1 (lift_c lc).2 (quarter _ _ (by decide) lc)
  intro A B γ b b'
  exact (top (A, B) (b, b', γ)).trans (sum3 (A, B) b b' γ)

end ChargeSquare

#print axioms ChargeSquare.rotation_part
#print axioms ChargeSquare.torus_part
#print axioms ChargeSquare.weight_of_rotation
#print axioms ChargeSquare.spin_from_rotations
