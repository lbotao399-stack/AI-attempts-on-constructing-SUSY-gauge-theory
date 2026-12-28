import XuGap.ActualFiniteBandUltralimitNativePlateauProduct
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
section NativePlateauMatrix
namespace ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (U : Ultrafilter ℕ) (S : JointSpectrum H) (e : ℕ → ℝ) (he : ∀ n, 0 ≤ e n)
    (hp : ∀ n, 0 < e n) (B D : NativeCutBlocks S e)

theorem nativePlateau_product_matrix (l n m : ℕ)
    (u v : ActualUltraPreHilbert U S e he) :
    ⟪embed U S e he u,nativeLimitBlock U S e he B l (n+2)
      (actualEnergyPlateau (actualJointSpectrum U S e he hp) n
        (nativeLimitBlock U S e he D (n+2) m (embed U S e he v)))⟫_ℂ =
    actualUltraLimit U (fun i => ⟪u.seq.val i,
      B.data l (n+2) i
        (S.read (auxSymbol (upperEnergyRamp n 0) (e i)) (D.data (n+2) m i (v.seq.val i)))⟫_ℂ) := by
  rw [nativePlateau_component U S e he hp]
  unfold nativeLimitBlock auxRead
  simp only [mapHilbert_embed,embed_inner]
  rfl

#print axioms XuGap.ActualUltraPreHilbert.nativePlateau_product_matrix
end ActualUltraPreHilbert
end NativePlateauMatrix
end XuGap
