import XuGap.BandSlope
import XuGap.SpinOnBand

/-!
# Identification of the null generator on the whole energy cut

The linear combination is formed before taking the derivative.
The second spatial coordinate uses the sign of the ordered Pauli
matrix in the superalgebra.
-/
noncomputable section
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {S : JointSpectrum H} {E : ℝ}
  {A B : Module.End ℂ S.resolution.smooth} {f g : FourMomentum → ℂ}

def CutRep (S : JointSpectrum H) (E : ℝ) (A : Module.End ℂ S.resolution.smooth)
    (f : FourMomentum → ℂ) : Prop :=
  BoundedSymbol f ∧ ∀ x : S.resolution.smooth, S.cut E (A x) = S.read f x

theorem CutRep.plus (a : CutRep S E A f) (b : CutRep S E B g) :
    CutRep S E (A + B) (fun p => f p + g p) := by
  have hs := S.sub (a.1.plus b.1) b.1
  simp only [add_sub_cancel_right] at hs
  refine ⟨a.1.plus b.1,fun x => ?_⟩
  rw [LinearMap.add_apply,Submodule.coe_add,map_add,a.2,b.2,sub_eq_iff_eq_add.mp hs.symm]
  rfl

theorem CutRep.minus (a : CutRep S E A f) (b : CutRep S E B g) :
    CutRep S E (A - B) (fun p => f p - g p) := by
  refine ⟨a.1.diff b.1,fun x => ?_⟩
  rw [LinearMap.sub_apply,Submodule.coe_sub,map_sub,a.2,b.2,S.sub a.1 b.1]
  rfl

theorem CutRep.scale (a : CutRep S E A f) (z : ℂ) :
    CutRep S E (z • A) (fun p => z * f p) := by
  refine ⟨a.1.scale z,fun x => ?_⟩
  rw [LinearMap.smul_apply,Submodule.coe_smul,map_smul,a.2,S.scale z a.1]
  rfl

def cutSpinSymbol (E : ℝ) (z : ℂ) (p : FourMomentum) :=
  let a (j : Fin 4) := momentumSymbol j E p
  a 0 + a 3 + conj z * (a 1 - Complex.I * a 2) +
    z * (a 1 + Complex.I * a 2) + (z * conj z) * (a 0 - a 3)

theorem spinSymbol_pair (z : ℂ) (p : FourMomentum) (hp : ‖p.2‖ ≤ p.1) :
    cutSpinSymbol E z p = (↑⟪jointVector p,nullChart z⟫_ℝ : ℂ) * energySymbol E p := by
  have hc (j : Fin 4) : jointVector p j = component j p := by
    cases j using Fin.cases
    · rw [component_zero]; rfl
    · rw [component_succ]; rfl
  rw [nullChart_spin]
  by_cases he : p.1 ≤ E <;> simp only [cutSpinSymbol,momentumSymbol,energySymbol,hp,he,hc,
    true_and,if_true,if_false] <;> ring

variable {ι L : Type*} [Group L] [TopologicalSpace L] [CompleteSpace H]
  (X : ContinuumSector S L ι) (he : 0 < E) (z : ℂ)

include he in
theorem ContinuumSector.spin_rep :
    CutRep S E (X.fields.susy.spinP z) (cutSpinSymbol E z) := by
  have h (j : Fin 4) : CutRep S E (X.fields.susy.P j) (momentumSymbol j E) :=
    ⟨momentum_bounded _ _,X.generators j _ he.le⟩
  exact ((((h 0).plus (h 3)).plus (((h 1).minus ((h 2).scale Complex.I)).scale (conj z))).plus
    (((h 1).plus ((h 2).scale Complex.I)).scale z)).plus (((h 0).minus (h 3)).scale (z*conj z))

#print axioms XuGap.CutRep.plus
#print axioms XuGap.CutRep.minus
#print axioms XuGap.CutRep.scale
#print axioms XuGap.spinSymbol_pair
#print axioms XuGap.ContinuumSector.spin_rep

end XuGap
