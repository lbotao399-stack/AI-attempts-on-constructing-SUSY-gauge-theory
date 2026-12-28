import XuGap.MovingDerivative
import XuGap.FourGenerators
noncomputable section
open Filter Topology
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable (S : JointSpectrum H) (G : Superalgebra S.resolution.smooth)
variable (p : EnergyCut (G.P 0) S.cut) {E r : ℝ} (he : 0 < E) (hr : 0 < r)
omit [CompleteSpace H] in
theorem actualSpinRep (he : 0 < E) (h : ∀ j, IsTranslationGenerator S j (G.P j)) (z : ℂ) :
    CutRep S E (G.spinP z) (cutSpinSymbol E z) := by
  have h' (j : Fin 4) : CutRep S E (G.P j) (momentumSymbol j E) :=
    ⟨momentum_bounded _ _,h j _ he.le⟩
  exact ((((h' 0).plus (h' 3)).plus (((h' 1).minus ((h' 2).scale Complex.I)).scale (conj z))).plus
    (((h' 1).plus ((h' 2).scale Complex.I)).scale z)).plus (((h' 0).minus (h' 3)).scale (z*conj z))

variable (z : ℂ)
include he hr in
omit [CompleteSpace H] in
theorem actualNullGenerator (hRep : ∀ z, CutRep S E (G.spinP z) (cutSpinSymbol E z)) :
    ∃ f : FourMomentum → ℂ, DirectionSymbol E (r • (2:ℝ) • nullChart z) f ∧
      S.read f = G.scaledRealCut z p he hr *
        G.scaledRealCut z p he hr := by
  have hb := hRep z
  have h : DirectionSymbol E (nullChart z) (cutSpinSymbol E z) :=
    ⟨hb.1,spinSymbol_pair z⟩
  refine ⟨fun p₀ => ((2:ℂ) * r) * cutSpinSymbol E z p₀, ⟨hb.1.scale _,?_⟩,?_⟩
  · intro p₀ hp
    dsimp only
    rw [spinSymbol_pair z p₀ hp,real_inner_smul_right,real_inner_smul_right]
    push_cast
    ring
  · let Q := G.scaledRealCut z p he hr
    have hq (u : H) : S.cut E (Q u) = Q u := by
      let a := p.core he.le u
      have ha := G.spin_preserve z p he (p.core_fixed he.le u)
      change S.cut E ((↑(Real.sqrt r) : ℂ) • (G.spin z a : H)) = _
      rw [map_smul,show S.cut E (G.spin z a) = G.spin z a from ha]
      rfl
    apply ContinuousLinearMap.ext
    intro u
    have ha : S.read (cutSpinSymbol E z) (p.core he.le u) = S.read (cutSpinSymbol E z) u :=
      congrArg (fun B : H →L[ℂ] H => B u) (h.right S)
    have hk : S.cut E ((Q * Q) u) = (Q * Q) u := hq (Q u)
    change _ = (Q * Q) u
    rw [S.scale _ hb.1,ContinuousLinearMap.smul_apply,← hk]
    unfold Q
    rw [G.realCut_square,map_smul,hb.2,ha]


omit [CompleteSpace H] in
theorem actualMovingNull (hRep : ∀ z, CutRep S E (G.spinP z) (cutSpinSymbol E z)) (Y : H →L[ℂ] H) (x : Momentum) :
    HasLineDerivAt ℝ (S.moving Y E r)
      (translationAction (G.scaledRealCut z p he hr * G.scaledRealCut z p he hr)
      (S.moving Y E r x)) x ((2:ℝ) • nullChart z) := by
  obtain ⟨f,h,hg⟩ := actualNullGenerator S G p he hr z hRep
  rw [← hg]
  exact h.derivative Y S x
#print axioms XuGap.actualSpinRep
#print axioms XuGap.actualNullGenerator
#print axioms XuGap.actualMovingNull
end XuGap
