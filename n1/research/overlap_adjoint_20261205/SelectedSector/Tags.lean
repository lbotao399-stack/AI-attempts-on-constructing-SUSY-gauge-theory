import SelectedSector.Smear

/-! Same tagged physical labels at the common and selected readings.
The unrotated charge variation of the odd primitive is an anticommutator. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 900000

variable {H W : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] {S : JointSpectrum H}
    {F : ContinuumFields S.resolution (Bool × W)}
    {Q bar : Fin 2 → Module.End ℂ W}

structure Tags (F : ContinuumFields S.resolution (Bool × W))
    (Q bar : Fin 2 → Module.End ℂ W) where
  K : ActualOperators8Labels F
  R : OriginalRealCompactTest → Bool → W →ₗ[ℂ] Module.End ℂ S.resolution.smooth
  read : ∀ f p w, R f p w = (F.smear (p,w) f.val).act
  parity : ∀ i, F.parity i = i.1
  hq : ∀ j p w, K.qLabel j (p,w) = (!p,Q j w)
  hb : ∀ j p w, K.barLabel j (p,w) = (!p,bar j w)

variable (B : Tags F Q bar)

include B in
theorem Tags.chiral (s : W) (hc : ∀ j, bar j s = 0) : Chiral F (false,s) :=
  chiral_label B.K B.R B.read bar s (fun j w => B.hb j false w) (B.parity _) hc

theorem Tags.primitive (i : Fin 2) (y : W) (f : OriginalRealCompactTest) :
    B.R f false (bar i y) = F.susy.bar i * B.R f true y + B.R f true y * F.susy.bar i := by
  have h := B.K.barIdentity i (true,y) f.val f.property.1
  rw [B.hb,B.parity] at h
  rw [B.read,B.read]
  exact h.symm

variable {Λ : Type} [MeasurableSpace Λ] (C : Common S F Λ)

/-- Physical zero-energy read on the common vacuum, linear on the
actual even labels. -/
def Tags.compress (f : OriginalRealCompactTest) : W →ₗ[ℂ] H where
  toFun w := S.cut 0 (B.R f false w F.vacuum)
  map_add' u v := by rw [map_add,LinearMap.add_apply,Submodule.coe_add,map_add]
  map_smul' z w := by rw [map_smul,LinearMap.smul_apply,Submodule.coe_smul,map_smul]; rfl

theorem Tags.compress_single (w : W) (f : OriginalRealCompactTest) :
    B.compress f w = S.cut 0 (single F (false,w) f) := by
  change S.cut 0 (B.R f false w F.vacuum) = _
  rw [B.read]
  rfl

include C in
theorem Tags.kill (i : Fin 2) (y : W) (f : OriginalRealCompactTest) :
    B.compress f (bar i y) = 0 := by
  have hΩ := (actualCommonGround_charge (F:=F) C.generator.cutoff F.vacuum C.ground i).2
  change S.cut 0 (B.R f false (bar i y) F.vacuum) = 0
  rw [B.primitive,LinearMap.add_apply,Module.End.mul_apply,Module.End.mul_apply,
    hΩ,map_zero,add_zero,C.bar_zero]

include C in
theorem Tags.point_read (w : W) (f : OriginalRealCompactTest) (hf : (∫ x, f.val x) = 1)
    (u : S.resolution.smooth) (hu : S.cut 0 u = u) :
    ⟪(u:H),B.compress f w⟫_ℂ = (F.form (false,w)).read 0 u F.vacuum := by
  rw [B.compress_single,←(S.cut_band 0).hermitian,hu]
  exact smear_ground C.move _ f hf hu C.ground

#print axioms XuGap.SelectedSector.Tags
#print axioms XuGap.SelectedSector.Tags.chiral
#print axioms XuGap.SelectedSector.Tags.primitive
#print axioms XuGap.SelectedSector.Tags.compress
#print axioms XuGap.SelectedSector.Tags.compress_single
#print axioms XuGap.SelectedSector.Tags.kill
#print axioms XuGap.SelectedSector.Tags.point_read
end XuGap.SelectedSector
