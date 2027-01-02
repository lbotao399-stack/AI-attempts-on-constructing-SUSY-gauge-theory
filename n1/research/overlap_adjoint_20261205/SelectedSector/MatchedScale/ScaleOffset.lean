import SelectedSector.PairedOffsets

/-! Cancel the stationary rows by evaluating the common ket at
the identity, before estimating the K additional scalar steps. -/
noncomputable section
open Set Filter Topology MeasureTheory
open scoped InnerProductSpace ComplexConjugate ENNReal
namespace XuGap.SelectedSector
set_option maxHeartbeats 1400000
open LatticeGap LatticeDag.Energy LatticeDag.BoundsSplit

open ActualFiniteSU2OverlapU01 ActualU03TrajectoryPacket948
open ActualU03FixedTrajectory948 ActualU03FitReality948 ActualU03UniformFit948

open ActualU03GaugeReading948
variable {X U : Type*} {H : RawHistory X U}
    {B : EveryDepth} {K : ℕ} {W : ℕ → ℕ → ℂ → ℂ} {R : ℝ}


variable (O : PairedOffsets B H K R W) {i N : ℕ} {t y : ℝ}

include O in
theorem PairedOffsets.compare (ht : |t| ≤ R/4) (hy : |y| ≤ R/4)
    (matchβ : fitReading (B.fit (i+B.l*K) N).packet (Fin.last N) B.κ t =
      fitReading (B.fit i (N+K)).packet (Fin.last (N+K)) B.κ y) :
    |(W (i+B.l*K) N t).re - (W i (N+K) y).re| ≤
      (O.error 0 + O.error K) * (B.P.sites (i+B.l*K) 0 : ℝ)^4 +
      ∑ j ∈ Finset.range K, O.cost j * (B.P.sites i j : ℝ)^4 := by
  obtain ⟨Y,u,hp,eu,hu,_⟩ := O.read (i+B.l*K) N t ht
  obtain ⟨Z,v,hq,ev,hv,d⟩ := O.read i (N+K) y hy
  have ha := RawHistory.identical B.scale hp hq matchβ 0
  have a := hu 0 (Nat.zero_le K)
  have b := hv (sharedLevel K (0 : Fin (N+1))) (by simp [sharedLevel])
  simp only [Fin.val_zero] at a
  have hk : (sharedLevel K (0 : Fin (N+1))).val = K := by simp [sharedLevel]
  rw [hk] at b
  rw [B.P.atStep_shift B.scale,B.P.atStep_shift B.scale,ha.1,ha.2,
    B.P.sites_shift B.scale,add_zero] at a
  have h := PairedStep.offset _ _ _ _ a b
  have e : |v K - v 0| ≤ ∑ j ∈ Finset.range K, O.cost j * (B.P.sites i j : ℝ)^4 :=
    offset_steps (fun j hj => d j hj (by omega))
  rw [eu,ev,B.P.sites_shift B.scale,add_zero,add_mul]
  exact (abs_sub_le _ (v K) _).trans (add_le_add h e)

#print axioms XuGap.SelectedSector.PairedOffsets.compare
end XuGap.SelectedSector
