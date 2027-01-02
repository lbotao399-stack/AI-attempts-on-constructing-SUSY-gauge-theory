import SelectedSector.Aligned

/-! No scalar cohomology relation or independent nonzero number
enters the collision chart. Its one source comparison is prior to
taking the finite part and uses the actual rotated A histories. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 350000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S : JointSpectrum H}
variable {W L : Type} [AddCommGroup W] [Module ℂ W] [Group L] [TopologicalSpace L]
variable {Q bar : Fin 2 → Module.End ℂ W} {s : W} {J : Current Q bar s}
    {Z : ContinuumSector S L (Bool × W)}
variable [MeasurableSpace L] {B : SpinKinematics Z.action} {M : Motion Z}
variable {N : Laws J Z.fields} {O : Orbit J M B}
variable {E V Y G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y] [Fintype G]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}
    {A : Rotations b q neutral G}
variable {ξ ξP : ℂ} {P : Periodic A ξ ξP} {R : Extraction}
variable {I : Labels b q bar}
variable {T : Type} {p : Separated T (N.Space Z)}
   {D : DottedSpin (N.Space Z) WeylPair}

def testClass (N : Laws J Z.fields) (I : Labels b q bar) (p : Separated T (N.Space Z))
    (j : T) : E →ₗ[ℂ] ℂ :=
  (p.eval j).comp ((N.equiv Z).symm.toLinearMap.comp I.now)

/-- Transport and spin information on the physical field space.
The tensors concern the specific primitive obtained from the mean. -/
structure Slots (N : Laws J Z.fields) (O : Orbit J M B) (P : Periodic A ξ ξP)
    (R : Extraction) (I : Labels b q bar) (D : DottedSpin (N.Space Z) WeylPair) : Prop where
  charge : D.q = (N.fields Z).bar 1
  fix : ∀ v, (∀ g, M.act N g v = v) → D.target v = v
  casimir : ∀ g w, D.casimir (M.act N g w) = M.act N g (D.casimir w)
  first : ∀ w, D.first w = D.fundamental w (spinUnit 0)
  spin : ∀ g w z, M.act N g (D.fundamental w z) =
    D.fundamental w (dottedMap (B.matrix g) z)
  tensors : ∀ k, ∃ d : SpinSlots 1 (2*k+4) →ₗ[ℂ] N.Space Z,
    (O.multiplet N).dottedTensor (n:=2*k+3) d ∧
      D.component k (P.preimage N R I O) = d (middleSlot k)

variable (d : Slots N O P R I D) (h : NeutralAction M I neutral)

include d h in
theorem Slots.applied : D.q (P.preimage N R I O) = P.mean N R I :=
  by rw [d.charge,P.q_read N O R I h]

include d h in
theorem Slots.target : D.target (D.q (P.preimage N R I O)) = D.q (P.preimage N R I O) := by
  rw [d.applied h]
  exact d.fix _ (P.scalar_act N O R I h)

include d h in
theorem Slots.decompose :
    DottedDecomposition (O.multiplet N) D (P.preimage N R I O) where
  charge := d.charge
  scalar g := by rw [d.applied h,P.scalar_act N O R I h]
  casimir := d.casimir
  first := d.first
  spin := d.spin
  tensors := d.tensors

def Matching (N : Laws J Z.fields) (P : Periodic A ξ ξP)
    (I : Labels b q bar) (τ : ℕ → ℝ) {p : Separated T (N.Space Z)} (Φ : AngularWord p Unit) : Prop :=
  ∀ j, Tendsto (fun n => Φ.test () j (τ n) -
    P.observed (testClass N I p j) (p.eval j (N.unit Z)) n) atTop (𝓝 0)

variable {τ : ℕ → ℝ} {Φ : AngularWord p Unit} (hm : Matching N P I τ Φ)
   (hτ : Tendsto τ atTop atTop)

include d h hm in
theorem Matching.value {v : ℂ} (e : v^2 = ξ) (j : T) :
    (R.part τ hτ).value (Φ.test () j) - v^2 * p.eval j (N.unit Z) =
      p.eval j (D.q (P.preimage N R I O)) := by
  rw [e,d.applied h,P.value R hτ (testClass N I p j) (p.eval j (N.unit Z)) _ (hm j),
    P.chosen]
  rfl

include d h hm in
theorem Matching.relation :
    Φ.part (R.part τ hτ) () - ξ • N.unit Z = D.q (P.preimage N R I O) := by
  apply p.detects
  intro j
  rw [map_sub,map_smul,smul_eq_mul,←Φ.test_part,d.applied h,
    P.value R hτ (testClass N I p j) (p.eval j (N.unit Z)) _ (hm j),P.chosen]
  rfl

#print axioms XuGap.SelectedSector.testClass
#print axioms XuGap.SelectedSector.Slots
#print axioms XuGap.SelectedSector.Slots.applied
#print axioms XuGap.SelectedSector.Slots.target
#print axioms XuGap.SelectedSector.Slots.decompose
#print axioms XuGap.SelectedSector.Matching
#print axioms XuGap.SelectedSector.Matching.value
#print axioms XuGap.SelectedSector.Matching.relation
end XuGap.SelectedSector
