import XuGap.SpinorCost

/-!
# Physical charges on the polarized band

A unit spinor fixes both the retained null ray and the complementary
charge for the descent. The choice is nonsingular at both poles.
-/
noncomputable section
open Real
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

def descentMate (u : WeylPair) : WeylPair := ![-u 1,u 0]

theorem descentMate_unit {u : WeylPair} (hu : spinRay u 0 = 1) :
    spinRay (descentMate u) 0 = 1 := by
  change Complex.normSq (-u 1) + Complex.normSq (u 0) = 1
  rw [Complex.normSq_neg,add_comm]
  exact hu

theorem descentMate_det {u : WeylPair} (hu : spinRay u 0 = 1) :
    conj (u 0) * descentMate u 1 - conj (u 1) * descentMate u 0 = 1 := by
  change conj (u 0) * u 0 - conj (u 1) * -u 1 = 1
  rw [mul_neg,sub_neg_eq_add,mul_comm _ (u 0),mul_comm _ (u 1),
    Complex.mul_conj,Complex.mul_conj,← Complex.ofReal_add]
  exact_mod_cast (show Complex.normSq (u 0) + Complex.normSq (u 1) = 1 from hu)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {P F : ℝ → H →L[ℂ] H} {G : Superalgebra D}
    {r : EnergyCut (G.P 0) F} {E : ℝ} {u : WeylPair}

theorem commute_spinEval_band (u : WeylPair) {A : Fin 2 → H →L[ℂ] H} {B : H →L[ℂ] H}
    (h : ∀ i, Commute B (A i)) : Commute B (spinEval u A) := by
  show B * spinEval u A = spinEval u A * B
  rw [spinEval,mul_add,add_mul,mul_smul_comm,mul_smul_comm,smul_mul_assoc,
    smul_mul_assoc,(h 0).eq,(h 1).eq]

theorem Superalgebra.ray_zero (Ω : D) (hΩ : G.P 0 Ω = 0) (he : 0 < E) (u : WeylPair) :
    G.rayQ r u E Ω = 0 ∧ G.rayBar r u E Ω = 0 := by
  have h := G.vacuum_cut (r := r) he Ω hΩ
  simp only [Superalgebra.rayQ,Superalgebra.rayBar,spinEval,Superalgebra.bandQ,
    Superalgebra.bandBar,dif_pos he.le,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply,(h 0).1,(h 0).2,(h 1).1,(h 1).2,smul_zero,add_zero,and_self]

theorem JointInterior.ray_commute [CompleteSpace H] (a : JointInterior G r P)
    (he : 0 < E) (u : WeylPair) :
    Commute (P E) (G.rayQ r u E) ∧ Commute (P E) (G.rayBar r u E) := by
  simp only [Superalgebra.rayQ,Superalgebra.rayBar,Superalgebra.bandQ,
    Superalgebra.bandBar,dif_pos he.le]
  exact ⟨commute_spinEval_band u (fun i => (a.commute he i).1),
    commute_spinEval_band u (fun i => (a.commute he i).2)⟩

theorem JointInterior.ray_charges [CompleteSpace H] (a : JointInterior G r P)
    (Ω : D) (hΩ : G.P 0 Ω = 0) (he : 0 < E) (hu : spinRay u 0 = 1) :
    (‖G.rayQ r u E‖ ≤ 2*√E ∧ G.rayQ r u E Ω = 0 ∧ Commute (P E) (G.rayQ r u E)) ∧
    (‖G.rayBar r u E‖ ≤ 2*√E ∧ G.rayBar r u E Ω = 0 ∧ Commute (P E) (G.rayBar r u E)) := by
  have x := G.unit_cost r he.le hu
  have y := Superalgebra.ray_zero (r := r) Ω hΩ he u
  have z := a.ray_commute he u
  exact ⟨⟨x.1,y.1,z.1⟩,⟨x.2,y.2,z.2⟩⟩

#print axioms XuGap.descentMate_unit
#print axioms XuGap.descentMate_det
#print axioms XuGap.commute_spinEval_band
#print axioms XuGap.Superalgebra.ray_zero
#print axioms XuGap.JointInterior.ray_commute
#print axioms XuGap.JointInterior.ray_charges
end XuGap
