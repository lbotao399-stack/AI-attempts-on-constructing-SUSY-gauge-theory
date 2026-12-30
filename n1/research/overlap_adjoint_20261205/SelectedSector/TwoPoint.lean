import SelectedSector.CutResidual
import SelectedSector.FarTests

/-! The weak two-point test uses the empty word only. The four-point
test has a fixed spacelike bra, with one upper bound on its real
part, on a cofinal family of actual finite translation grids. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 2100000


variable {E V Y G : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup Y] [Module ℂ Y] [Fintype G]
    {b : Y →ₗ[ℂ] E} {q : E →ₗ[ℂ] V} {neutral : Submodule ℂ E}
    {A : Rotations b q neutral G}
variable {ξ ξP : ℂ} {P : Periodic A ξ ξP}
variable {H W Λ : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [AddCommGroup W] [Module ℂ W] [MeasurableSpace Λ]
    {S : JointSpectrum H} {F : ContinuumFields S.resolution (Bool × W)}
    {C : Common S F Λ} {Q bar : Fin 2 → Module.End ℂ W} {s : W}
    {I : Labels b q bar} {X : Sites} {a : OriginalRealCompactTest} {g : G}

structure Correlations (F : ContinuumFields S.resolution (Bool × W))
    (s : W) (I : Labels b q bar) (P : Periodic A ξ ξP) (g : G) (X : Sites) : Prop where
  spatial : SpatialRow P g
  two : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, ∃ k,
    ‖⟪(F.vacuum:H),X.residual F s I P g n k⟫_ℂ‖ < ε
  four : FarTests (fun n k m =>
    ⟪actualFarMeanLiteral S m (X.anchor F s),X.residual F s I P g n k⟫_ℂ) Complex.re

variable (u : Correlations F s I P g X)
    (B : Tags F Q bar) (h : ∀ j, bar j s = 0) (ha : (∫ x, a.val x) = 1)

include u B C h ha in
theorem Correlations.empty :
    ⟪(F.vacuum:H),S.cut 0 (ordered F (false,s) a a) - ξ • (F.vacuum:H)⟫_ℂ = 0 := by
  have ht : FarTests (fun n k _ => ⟪(F.vacuum:H),X.residual F s I P g n k⟫_ℂ)
      (fun z => ‖z‖) := by
    intro ε he
    apply (u.two ε he).mono
    rintro n ⟨k,hk⟩
    exact ⟨k,Frequently.of_forall fun _ => hk⟩
  apply norm_le_zero_iff.mp
  refine ht.bound continuous_norm ?_ (u.spatial.residual_limit (C:=C) B h ha X I F.vacuum)
  intro n k
  have he : ⟪(F.vacuum:H),X.residual F s I P g n k⟫_ℂ =
      ⟪(F.vacuum:H),S.cut 0 (X.residual F s I P g n 0)⟫_ℂ := by
    conv_lhs => lhs; rw [←C.ground]
    rw [(S.cut_band 0).hermitian,X.cut (C:=C) B h ha,X.cut (C:=C) B h ha]
  rw [he]
  exact tendsto_const_nhds

include u B C h ha in
theorem Correlations.anchor :
    (⟪S.cut 0 (ordered F (false,s) a a),
      S.cut 0 (ordered F (false,s) a a) - ξ • (F.vacuum:H)⟫_ℂ).re ≤ 0 := by
  have hx := u.four.bound Complex.continuous_re
    (fun n k => X.far (C:=C) B h ha I P g n k _)
    (u.spatial.residual_limit (C:=C) B h ha X I _)
  have hc := B.chiral s h
  have he : S.cut 0 (X.anchor F s) = S.cut 0 (ordered F (false,s) a a) :=
    (hc.square C.generator C.ground C.move a (X.first 0 0) (X.second 0 0) ha
      (probe_mass _ _) (probe_mass _ _)).trans (hc.square C.generator C.ground C.move
        a a a ha ha ha).symm
  let z := S.cut 0 (ordered F (false,s) a a) - ξ • (F.vacuum:H)
  have hz : S.cut 0 z = z := by
    unfold z
    rw [map_sub,(S.cut_band 0).idem,map_smul,C.ground]
  change (⟪_,z⟫_ℂ).re ≤ 0
  conv_lhs => arg 1; lhs; rw [←he]
  rw [(S.cut_band 0).hermitian,hz]
  exact hx

include u B C h ha in
theorem Correlations.cut :
    S.cut 0 (ordered F (false,s) a a) = ξ • (F.vacuum:H) :=
  two_four (u.empty (C:=C) B h ha) (u.anchor (C:=C) B h ha)

include u B h ha in
theorem Correlations.square :
    ∀ᵐ l ∂C.ν, (C.rn (single F (false,s) a) l)^2 = ξ :=
  C.same_square _ (B.chiral s h) a ha ξ (u.cut (C:=C) B h ha)

#print axioms XuGap.SelectedSector.Correlations
#print axioms XuGap.SelectedSector.Correlations.empty
#print axioms XuGap.SelectedSector.Correlations.anchor
#print axioms XuGap.SelectedSector.Correlations.cut
#print axioms XuGap.SelectedSector.Correlations.square
end XuGap.SelectedSector
