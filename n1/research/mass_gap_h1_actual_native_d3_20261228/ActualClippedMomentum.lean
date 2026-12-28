import XuGap.ActualNativeChargeRaw
import XuGap.ActualDiagonalNativeCore
import XuGap.ActualFiniteBandUltralimitNativeMoment
noncomputable section
open Filter Topology
open scoped InnerProductSpace
namespace XuGap
namespace ActualUltraPreHilbert
def actualClippedMomentum (j:Fin 4) (m:ℕ) (p:FourMomentum):ℂ :=
  ↑(max (-(m:ℝ)) (min (m:ℝ) (component j p)))
theorem actualClippedMomentum_continuous (j:Fin 4) (m:ℕ):
    Continuous (actualClippedMomentum j m):=
  Complex.continuous_ofReal.comp (continuous_const.max (continuous_const.min (component_continuous j)))
theorem actualClippedMomentum_bound (j:Fin 4) (m:ℕ) (p:FourMomentum):
    ‖actualClippedMomentum j m p‖≤m := by
  rw [actualClippedMomentum,Complex.norm_real,Real.norm_eq_abs]
  apply abs_le.mpr
  exact ⟨le_max_left _ _,max_le (by linarith [Nat.cast_nonneg (α:=ℝ) m]) (min_le_left _ _)⟩
theorem actualClippedMomentum_bounded (j:Fin 4) (m:ℕ):
    BoundedSymbol (actualClippedMomentum j m):=
  ⟨(actualClippedMomentum_continuous j m).measurable,m,actualClippedMomentum_bound j m⟩
theorem actualClippedMomentum_eq (j:Fin 4) (m:ℕ) (p:FourMomentum)
    (hf:‖p.2‖≤p.1) (h:p.1≤m):
    actualClippedMomentum j m p=↑(component j p) := by
  have h':|component j p|≤(m:ℝ):=(component_future j p hf).trans h
  obtain ⟨h1,h2⟩:=abs_le.mp h'
  simp [actualClippedMomentum,min_eq_right h2,max_eq_right h1]

variable {H:Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  (U:Ultrafilter ℕ) (S:JointSpectrum H) (e:ℕ→ℝ) (hp:∀ n,0<e n)
theorem actualClippedMomentum_native (j:Fin 4) (m:ℕ) :
    (actualJointSpectrum U S e (fun n=>(hp n).le) hp).read (actualClippedMomentum j m)=
      auxRead U S e (fun n=>(hp n).le) (actualClippedMomentum j m)
        (actualClippedMomentum_bounded j m) m (actualClippedMomentum_bound j m) := by
  rw [actualJointSpectrum_continuous U S e _ hp _ _ (actualClippedMomentum_continuous j m)]
  exact readBounded_eq U S e _ _ _ _ (actualClippedMomentum_bound j m)

#print axioms XuGap.ActualUltraPreHilbert.actualClippedMomentum_continuous
#print axioms XuGap.ActualUltraPreHilbert.actualClippedMomentum_bound
#print axioms XuGap.ActualUltraPreHilbert.actualClippedMomentum_bounded
#print axioms XuGap.ActualUltraPreHilbert.actualClippedMomentum_eq
#print axioms XuGap.ActualUltraPreHilbert.actualClippedMomentum_native
end ActualUltraPreHilbert
end XuGap
