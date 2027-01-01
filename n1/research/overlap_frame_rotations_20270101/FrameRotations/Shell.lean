import FrameRotations.Bounds

/-! Preservation of the original shell implication on its full domain, with the same variation witnesses and no change to the limiting bracket. -/

noncomputable section

open Filter Topology Set Function
open GoT GoT.WardLib GoT.WardLib.UnitaryMean GoT.WardLib.Reducible
open LatticeGap LatticeDag LatticeDag.RingSplit
namespace FrameRotations

variable {M : Free} {T : Theory} {F H : Frame M T}

theorem Near.shell (h : Near F H) (hr : H.r = F.r) (z : F.Sizes) (b : F.Shell) :
    H.Shell := by
  rintro m a k n eq g gm S hs par ne ⟨C,t⟩ σ w V E₀ V₀ u cl e v
  obtain ⟨D,d,x⟩ := h.symm.bounded a
  obtain ⟨Y,_,y⟩ := h.bounded (a+1)
  have s := b m a k n eq g gm S hs par ne
  have f : ∀ i (S' : T.dim a) (E' : T.dim (a+1)), (S' : T.L) = S →
      (E' : T.L) = T.δb 0 S →
      ‖F.J a i S'‖ ≤ D * |C| * Y * F.r i ^ (-(1 / 2) + 4 / 100 : ℝ) *
        ‖F.J (a+1) i E'‖ := by
    intro i S' E' hS hE
    have p := t i S' E' hS hE
    rw [hr] at p
    exact sandwich (Real.rpow_nonneg (zero_le_one.trans (z.r_pos i)) _) d
      (x i S') p (y i E') (norm_nonneg _)
  obtain ⟨B,Bh,Bt⟩ := s ⟨_,f⟩ σ w V E₀ V₀ u cl (h.symm.to_map u e) (h.symm.to_map u v)
  exact ⟨B,Bh,h.to_map u Bt⟩

theorem Near.variations (h : Near F H) (hc : H.c = F.c) (f : F.Free3) :
    ∀ α N σ u v, Tendsto σ atTop atTop → H.To N σ u v →
      H.To (N+1) σ (fun i => H.c (σ i) • T.δb α (u i)) (M.δb N α v) := by
  intro α N σ u v t z
  rw [hc]
  exact h.to_map t (f.δb α N σ u v t (h.symm.to_map t z))

end FrameRotations

#print axioms FrameRotations.Near.shell
#print axioms FrameRotations.Near.variations
