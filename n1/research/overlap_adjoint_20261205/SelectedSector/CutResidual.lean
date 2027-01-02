import SelectedSector.SpatialRow

/-! The true common zero cut removes the two independent smear
widths before the shell is taken to zero. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1200000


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
variable (C : Common S F Λ) (B : Tags F Q bar)
    (h : ∀ j, bar j s = 0) (ha : (∫ x, a.val x) = 1)

include B C h ha in
omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
theorem Sites.cut (X : Sites) (I : Labels b q bar) (P : Periodic A ξ ξP)
    (g : G) (n k : ℕ) :
    S.cut 0 (X.residual F s I P g n k) =
      S.cut 0 (ordered F (false,s) a a) - P.number g n • (F.vacuum:H) -
        B.compress a (I.now (P.u g n)) := by
  have hc := B.chiral s h
  have he := (hc.square C.generator C.ground C.move a (X.first n k) (X.second n k)
    ha (probe_mass _ _) (probe_mass _ _)).trans (hc.square C.generator C.ground C.move
      a a a ha ha ha).symm
  rw [Sites.residual,map_sub,map_sub,map_smul,C.ground,he,B.compress_single]
  exact congrArg (_ - ·) (smear_cut C.move _ (X.middle n k) a (probe_mass _ _) ha C.ground)

include B C h ha in
theorem SpatialRow.residual_limit (r : SpatialRow P g) (X : Sites)
    (I : Labels b q bar) (w : H) :
    Tendsto (fun n => ⟪w,S.cut 0 (X.residual F s I P g n 0)⟫_ℂ) atTop
      (𝓝 ⟪w,S.cut 0 (ordered F (false,s) a a) - ξ • (F.vacuum:H)⟫_ℂ) := by
  have hx : Tendsto (P.number g) atTop (𝓝 ξ) := by
    simpa only [sub_add_cancel,zero_add] using (P.regular g).add_const ξ
  have he := ((tendsto_const_nhds (x:=S.cut 0 (ordered F (false,s) a a))).sub
    (hx.smul_const (F.vacuum:H))).sub (r.vanish C B I a)
  simp_rw [X.cut (C:=C) B h ha]
  simpa only [sub_zero] using (tendsto_const_nhds (x:=w)).inner (𝕜:=ℂ) he

include C B h ha in
omit [FiniteDimensional ℂ E] [FiniteDimensional ℂ V] in
theorem Sites.far (X : Sites) (I : Labels b q bar) (P : Periodic A ξ ξP)
    (g : G) (n k : ℕ) (w : H) :
    Tendsto (fun m => ⟪actualFarMeanLiteral S m w,X.residual F s I P g n k⟫_ℂ)
      atTop (𝓝 ⟪w,S.cut 0 (X.residual F s I P g n 0)⟫_ℂ) := by
  have he := (actualFarLiteral_strong S w).inner (𝕜:=ℂ)
    (tendsto_const_nhds (x:=X.residual F s I P g n k))
  rw [(S.cut_band 0).hermitian,X.cut (C:=C) B h ha] at he
  rw [X.cut (C:=C) B h ha]
  exact he

#print axioms XuGap.SelectedSector.Sites.cut
#print axioms XuGap.SelectedSector.SpatialRow.residual_limit
#print axioms XuGap.SelectedSector.Sites.far
end XuGap.SelectedSector
