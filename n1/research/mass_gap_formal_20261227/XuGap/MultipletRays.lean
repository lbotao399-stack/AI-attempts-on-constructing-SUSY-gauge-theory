import XuGap.MultipletMomentum
import XuGap.MovingDerivative

/-!
# Polarized lower momenta and their real null directions
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap

variable {H L ι V τ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [Group L] [TopologicalSpace L] [AddCommGroup V] [Module ℂ V]
    {S : JointSpectrum H} {X : ContinuumSector S L ι}
    {F : PointMultiplet X.fields.susy V τ} (a : MultipletLabels X F)
    {E : ℝ}

omit [CompleteSpace H] in
theorem JointSpectrum.add_symbols {f g : FourMomentum → ℂ} (S : JointSpectrum H)
    (hf : BoundedSymbol f) (hg : BoundedSymbol g) :
    S.read (fun p => f p + g p) = S.read f + S.read g := by
  have h := S.sub (hf.plus hg) hg
  simp only [add_sub_cancel_right] at h
  exact sub_eq_iff_eq_add.mp h.symm

def pairMomentum (S : JointSpectrum H) (E : ℝ) (u z : WeylPair) :=
  spinColumn (fun i => spinColumn (bandMomentum S E i)) u z

def pairMultiplier (E : ℝ) (u z : WeylPair) (p : FourMomentum) : ℂ :=
  let k := fun j => momentumSymbol j E p
  u 0 * (z 0 * (k 0 + k 3) + z 1 * (k 1 - Complex.I * k 2)) +
  u 1 * (z 0 * (k 1 + Complex.I * k 2) + z 1 * (k 0 - k 3))

theorem pairMultiplier_symbol (E : ℝ) (u z : WeylPair) :
    BoundedSymbol (pairMultiplier E u z) := by
  have h (i : Fin 4) := momentum_bounded i E
  exact ((((h 0).plus (h 3)).scale (z 0)).plus
      (((h 1).diff ((h 2).scale Complex.I)).scale (z 1))).scale (u 0) |>.plus
      (((((h 1).plus ((h 2).scale Complex.I)).scale (z 0)).plus
      (((h 0).diff (h 3)).scale (z 1))).scale (u 1))

theorem pairMultiplier_on (E : ℝ) (u z : WeylPair) (p : FourMomentum) (hp : ‖p.2‖ ≤ p.1)
    (he : p.1 ≤ E) : pairMultiplier E u z p = momentumPair (jointVector p) u z := by
  simp only [pairMultiplier,momentumPair_apply,spinSymbol,momentumSymbol,hp,he,true_and,
    if_true,jointVector_component]
  ring

omit [CompleteSpace H] in
theorem JointSpectrum.pair_read (S : JointSpectrum H) (E : ℝ) (u z : WeylPair) :
    S.read (pairMultiplier E u z) = pairMomentum S E u z := by
  have h (i : Fin 4) := momentum_bounded i E
  have f := (h 0).plus (h 3)
  have g := (h 1).diff ((h 2).scale Complex.I)
  have k := (h 1).plus ((h 2).scale Complex.I)
  have l := (h 0).diff (h 3)
  unfold pairMultiplier
  rw [S.add_symbols (((f.scale _).plus (g.scale _)).scale _)
    (((k.scale _).plus (l.scale _)).scale _),S.scale _ ((f.scale _).plus (g.scale _)),
    S.scale _ ((k.scale _).plus (l.scale _)),S.add_symbols (f.scale _) (g.scale _),
    S.add_symbols (k.scale _) (l.scale _),S.scale _ f,S.scale _ g,S.scale _ k,S.scale _ l,
    S.add_symbols (h 0) (h 3),S.sub (h 1) ((h 2).scale _),S.add_symbols (h 1) ((h 2).scale _),
    S.sub (h 0) (h 3),S.scale _ (h 2)]
  simp [pairMomentum,spinColumn,spinEval,bandMomentum]

theorem MultipletLabels.pair_derivative (he : 0 ≤ E) (u z : WeylPair) (v : V) :
    a.read (F.rightHook.direction v u z) E =
      translationAction (pairMomentum S E u z) (a.read v E) := by
  simp only [HookFrame.direction,PointMultiplet.rightHook,pairMomentum,spinColumn,spinEval,
    LinearMap.coe_mk,AddHom.coe_mk,LinearMap.add_apply,LinearMap.smul_apply,map_add,
    map_smul,Pi.add_apply,Pi.smul_apply,a.derivative he,translationAction,gradedAction_even,
    add_mul,mul_add,smul_mul_assoc,mul_smul_comm]
  module

def rayMomentum (S : JointSpectrum H) (E : ℝ) (u : WeylPair) :=
  pairMomentum S E u (conj u)

def rayMultiplier (E : ℝ) (u : WeylPair) :=
  pairMultiplier E u (conj u)

theorem rayMultiplier_symbol (E : ℝ) (u : WeylPair) :
    DirectionSymbol E ((1:ℝ) • spinRay u) (rayMultiplier E u) := by
  refine ⟨pairMultiplier_symbol _ _ _,?_⟩
  intro p hp
  rw [one_smul,spinRay_pair]
  by_cases he : p.1 ≤ E
  · rw [rayMultiplier,pairMultiplier_on E _ _ p hp he,momentumPair_apply]
    simp [energySymbol,he]
  simp [rayMultiplier,pairMultiplier,momentumSymbol,energySymbol,he]

omit [CompleteSpace H] in
theorem JointSpectrum.ray_read (S : JointSpectrum H) (E : ℝ) (u : WeylPair) :
    S.read (rayMultiplier E u) = rayMomentum S E u :=
  S.pair_read E u (conj u)

theorem MultipletLabels.ray_derivative (he : 0 ≤ E) (u : WeylPair) (v : V) :
    a.read (F.rightHook.direction v u (conj u)) E =
      translationAction (rayMomentum S E u) (a.read v E) := a.pair_derivative he _ _ v

#print axioms XuGap.JointSpectrum.add_symbols
#print axioms XuGap.pairMultiplier_symbol
#print axioms XuGap.pairMultiplier_on
#print axioms XuGap.JointSpectrum.pair_read
#print axioms XuGap.MultipletLabels.pair_derivative
#print axioms XuGap.rayMultiplier_symbol
#print axioms XuGap.JointSpectrum.ray_read
#print axioms XuGap.MultipletLabels.ray_derivative

end XuGap
