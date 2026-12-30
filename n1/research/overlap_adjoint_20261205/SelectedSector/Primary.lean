import SelectedSector.HeatedSwap
import SelectedSector.OneChirality
import SelectedSector.CentralField
import SelectedSector.GroundTurn
import SelectedSector.HeatAlphabet

/-! Physical data before forming ContinuumFields. The dynamical
identities use the raw one-chirality variations, the original
reflection, positive heat matrices and the indicated limits. There
is no cyclic compact roster or parity operator among these data. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


open NativeSchwartz
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {S : JointSpectrum H}
variable [CompleteSpace H]
variable {V : Type} [AddCommGroup V] [Module ℂ V] {D : Variations S V}

variable {W L J : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]

structure Primary (D : Variations S V) (W L J : Type)
    [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L] where
  direction : Directions D
  time : TimeWard D
  empty : V
  normalized : ‖(D.read empty:H)‖ = 1
  rest : D.moment empty 0 = 0
  excitation : ∃ w, D.moment w 0 ≠ 0
  P : ActualOriginalPoincareFiber (L:=L) S
  turns : Turns P (fun w => (D.read w:H))
  z : L
  square : z*z = 1
  center : ∀ g, z*g = g*z
  trivial : ∀ x, P.P z x = x
  a : L →* Module.End ℂ W
  M : Bool × W → OriginalU06HeatFamily851 S
  b : J → Bool × W
  orbit : ∀ i : Bool × W, ∃ Z : Finset J, ∃ c : L → J → ℂ,
    (∀ j ∈ Z, Continuous (fun l => c l j)) ∧ ∀ l,
      Match D (boundary (M (i.1,a l i.2))) (Reading.combine Z (c l) (boundary ∘ (M ∘ b)))
  reach : HeatReach M (D.read empty)
  add : ∀ p u v, Match D (boundary (M (p,u+v)))
    ((boundary (M (p,u))).add (boundary (M (p,v))))
  scale : ∀ p (c : ℂ) u, Match D (boundary (M (p,c • u))) ((boundary (M (p,u))).scale c)
  spin : ∀ g i, SpinTest D P g (M i) (M (i.1,a g i.2))
  parity : ∀ i : Bool × W, Match D (boundary (M (i.1,a z i.2)))
    ((boundary (M i)).scale (actualRNFieldParityScalar i.1))
  swap : ∀ u v : Insert (Bool × W), apart (tsupport u.f) (tsupport v.f) →
    HeatedSwap D M u v u.i.1 v.i.1
  flip : Bool → W → W
  involutive : ∀ p, Function.Involutive (flip p)
  reflect : ∀ p x, Match D (boundary (M (p,flip p x))) (boundary (M (p,x))).adj
  q : Fin 2 → Module.End ℂ W
  bar : Fin 2 → Module.End ℂ W
  lam : ℂ
  c : ℂ
  ward : ∀ i p x, FirstWard D (M (p,x)) (M (!p,c • q i x)) p (D.q i) (D.bar i)
  reflectedLabel : ∀ i p x, Match D
    (boundary (M (!p,originalPrimaryAdjointLabel851 bar lam c i x)))
    ((boundary (M (!p,c • q i (flip p x)))).adj.scale (if p then 1 else -1))

variable (R : Primary D W L J)

abbrev Primary.K : OriginalU11RawFlux851 (V:=V) S := R.direction.flux R.time

abbrev Primary.G : Superalgebra S.resolution.smooth := (R.K.wordFlux S).superalgebra S

abbrev Primary.Ω : S.resolution.smooth := D.read R.empty

abbrev Primary.grade : Grading S.resolution.smooth := spinGrade R.P R.z R.square

def Primary.smear (f : SpaceTest) (p : Bool) : W →ₗ[ℂ] Module.End ℂ S.resolution.smooth where
  toFun w := originalU06ActualSmear851 (R.M (p,w)) f
  map_add' u v := (R.add p u v).add_smear f
  map_smul' c u := (R.scale p c u).smul_smear f

theorem Primary.basis : BasisTests D R.M R.b := by
  rintro ⟨p,w⟩
  obtain ⟨Z,c,_,hc⟩ := R.orbit (p,w)
  refine ⟨Z,c 1,?_⟩
  simpa only [map_one,Module.End.one_apply] using hc 1

theorem Primary.adjoint (i : Bool × W) (t : ℝ) (ht : 0 < t) (u v : H) :
    ⟪u,(R.M (i.1,R.flip i.1 i.2)).matrix t v⟫_ℂ = conj ⟪v,(R.M i).matrix t u⟫_ℂ :=
  (R.reflect i.1 i.2).reflected t ht u v

#print axioms XuGap.SelectedSector.Primary
#print axioms XuGap.SelectedSector.Primary.K
#print axioms XuGap.SelectedSector.Primary.G
#print axioms XuGap.SelectedSector.Primary.Ω
#print axioms XuGap.SelectedSector.Primary.grade
#print axioms XuGap.SelectedSector.Primary.smear
#print axioms XuGap.SelectedSector.Primary.basis
#print axioms XuGap.SelectedSector.Primary.adjoint
end XuGap.SelectedSector
