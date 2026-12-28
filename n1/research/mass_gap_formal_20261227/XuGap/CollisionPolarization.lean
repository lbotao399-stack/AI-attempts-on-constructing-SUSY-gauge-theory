import XuGap.CollisionSpace

/-!
# Polarizations of the current and of its even descendants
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

theorem CollisionSpace.polar (h : CollisionSpace Y s W) (d y : WeylPair) (i : Fin 2) :
    F.rightHook.q d (F.rightHook.j i y) ∈ W := by
  simp only [HookFrame.q,HookFrame.j,spinEval,LinearMap.add_apply,LinearMap.smul_apply,
    map_add,map_smul]
  exact W.add_mem (W.smul_mem _ (W.add_mem (W.smul_mem _ (h.descendant _ _ _))
    (W.smul_mem _ (h.descendant _ _ _)))) (W.smul_mem _ (W.add_mem
    (W.smul_mem _ (h.descendant _ _ _)) (W.smul_mem _ (h.descendant _ _ _))))

theorem CollisionSpace.slot (h : CollisionSpace Y s W) (d : WeylPair) (i : Fin 2)
    (y : WeylPair) : F.slotA d i y ∈ W := W.smul_mem _ (h.polar d y i)

theorem CollisionSpace.light (h : CollisionSpace Y s W) (u : WeylPair) :
    F.rayCurrent u ∈ W := by
  rw [F.slot_ray]
  exact spin_mem W (fun i => h.slot _ i _) u

theorem CollisionSpace.covector (h : CollisionSpace Y s W) (d : WeylPair) (w : Momentum) :
    F.covector d w ∈ W := by
  rw [PointMultiplet.covector,F.oneForm_read]
  apply W.sum_mem
  intro j _
  apply W.smul_mem
  exact pauli_mem W (fun i => W.smul_mem _ (h.polar d (spinUnit i.2) i.1)) j

theorem CollisionSpace.mixed (h : CollisionSpace Y s W) (d : WeylPair) (i k : Fin 2) :
    F.mixedB d i k ∈ W := by
  unfold PointMultiplet.mixedB PointMultiplet.slotA
  simp only [HookFrame.p,HookFrame.q,HookFrame.j,spinEval,LinearMap.add_apply,
    LinearMap.smul_apply,map_add,map_smul]
  refine W.sub_mem (W.smul_mem _ (W.smul_mem _ ?_)) (W.smul_mem _ ?_)
  · exact W.add_mem (W.smul_mem _ (W.add_mem (W.smul_mem _ (h.charge _ _ _ _))
      (W.smul_mem _ (h.charge _ _ _ _)))) (W.smul_mem _ (W.add_mem
      (W.smul_mem _ (h.charge _ _ _ _)) (W.smul_mem _ (h.charge _ _ _ _))))
  exact W.add_mem (W.smul_mem _ (W.add_mem (W.smul_mem _ (h.derivative _ _ _ _))
    (W.smul_mem _ (h.derivative _ _ _ _)))) (W.smul_mem _ (W.add_mem
    (W.smul_mem _ (h.derivative _ _ _ _)) (W.smul_mem _ (h.derivative _ _ _ _))))

#print axioms XuGap.CollisionSpace.polar
#print axioms XuGap.CollisionSpace.slot
#print axioms XuGap.CollisionSpace.light
#print axioms XuGap.CollisionSpace.covector
#print axioms XuGap.CollisionSpace.mixed

end XuGap
