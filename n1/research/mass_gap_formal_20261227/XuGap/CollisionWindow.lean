import XuGap.CollisionPolarization
import XuGap.WindowChoice

/-!
# A single finite tensor window for the entire collision list
-/
noncomputable section
open MeasureTheory Filter Topology Set
open scoped InnerProductSpace ComplexConjugate ENNReal Classical
namespace XuGap

variable {V τ : Type} [AddCommGroup V] [Module ℂ V]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Λ ι : Type} [Group Λ] [TopologicalSpace Λ] {J : JointSpectrum H}
    {Z : ContinuumSector J Λ ι} {F : PointMultiplet Z.fields.susy V τ}
    {C : MultipletChart Z F}
    [MeasurableSpace Λ] {B : SpinKinematics Z.action} {R : PointLorentz C B}
    {P : PointParity R} {B₀ : TensorBasis V}
variable {Y : SpecialTensor R} {s : V} {W : Submodule ℂ V}

theorem CollisionSpace.velocity (h : CollisionSpace Y s W) (u : WeylPair) (w : Momentum) :
    Y.velocity u w ∈ W := by
  unfold SpecialTensor.velocity PointMultiplet.velocityB
  apply W.sum_mem
  intro j _
  apply W.smul_mem
  apply pauli_mem
  intro i
  unfold PointMultiplet.columnB
  refine spin_mem W ?_ u
  intro k
  unfold PointMultiplet.slotB
  apply W.add_mem
  · apply W.smul_mem
    unfold altEntry
    split_ifs
    · exact W.zero_mem
    · exact h.table _
    exact W.neg_mem (h.table _)
  exact W.smul_mem _ (h.mixed _ _ _)

theorem CollisionSpace.list (h : CollisionSpace Y s W) :
    CollisionList Y s (fun _ v w => v ∈ W ∧ w ∈ W) := by
  have e {v w : V} (hv : v ∈ W) (hw : w ∈ W) :
      onBoth (fun x y => x ∈ W ∧ y ∈ W) v w := ⟨⟨hv,hw⟩,hw,hv⟩
  exact ⟨⟨h.scalar,h.scalar⟩,fun _ _ => e h.scalar (h.slot _ _ _),
    fun _ => e h.scalar (h.light _),fun _ _ => e (h.covector _ _) h.scalar,
    fun _ _ => e (h.velocity _ _) h.scalar,fun _ _ => e (h.covector _ _) (h.light _)⟩

variable {m : ℕ}

def TensorWindow.contains (A : TensorWindow B₀ m) (Y : SpecialTensor R) (s : V) :=
  CollisionList Y s (fun _ v w => A.covers v ∧ A.covers w)

theorem TensorBasis.collision_window (B₀ : TensorBasis V) (Y : SpecialTensor R) (s : V) :
    ∃ m, ∃ A : TensorWindow B₀ m, A.contains Y s := by
  let L := Finset.univ.image (Y.collisionLabel s)
  have h : CollisionSpace Y s (Submodule.span ℂ (L : Set V)) :=
    fun i => Submodule.subset_span (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  obtain ⟨m,A,ha⟩ := B₀.cover L
  exact ⟨m,A,h.list.map (fun _ _ _ k =>
    ⟨A.covers_span L ha k.1,A.covers_span L ha k.2⟩)⟩

#print axioms XuGap.CollisionSpace.velocity
#print axioms XuGap.CollisionSpace.list
#print axioms XuGap.TensorBasis.collision_window

end XuGap
