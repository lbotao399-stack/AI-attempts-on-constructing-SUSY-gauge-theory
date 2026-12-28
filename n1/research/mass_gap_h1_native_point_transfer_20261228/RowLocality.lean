import D4Bridge.NativeShift

/-! A signed identity between two independently translated rows on the
original smooth domain gives a signed identity on the native core. -/
noncomputable section
open MeasureTheory Filter Topology Set Metric
open scoped SchwartzMap InnerProductSpace FourierTransform
namespace XuGap.NativeSchwartz

set_option maxHeartbeats 600000

open ActualUltraPreHilbert
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {S : JointSpectrum H}
    (e : ℕ → ℝ)
    (U : Ultrafilter ℕ) (he : ∀ i, 0 < e i)
    (F : ℕ → Module.End ℂ S.resolution.smooth) (R : OriginalRowModel S e he F)

theorem row_locality [CompleteSpace H]
    (D G B : ℕ → Module.End ℂ S.resolution.smooth)
    (RD : OriginalRowModel S e he D) (RG : OriginalRowModel S e he G)
    (RB : OriginalRowModel S e he B)
    (hD : ∀ i (u v : S.resolution.smooth), ⟪(F i u:H),(v:H)⟫_ℂ = ⟪(u:H),(D i v:H)⟫_ℂ)
    (hB : ∀ i (u v : S.resolution.smooth), ⟪(G i u:H),(v:H)⟫_ℂ = ⟪(u:H),(B i v:H)⟫_ℂ)
    (x y : Momentum) (z : ℂ)
    (loc : ∀ i, shiftArray e F y i * shiftArray e G x i =
      z • (shiftArray e G x i * shiftArray e F y i)) :
    let L := (actualJointSpectrum U S e (fun i => (he i).le) he).shiftCore y ((actualRowRapid U S e he F R).linear _)
    let M := (actualJointSpectrum U S e (fun i => (he i).le) he).shiftCore x ((actualRowRapid U S e he G RG).linear _)
    L * M = z • (M * L) := by
  dsimp only
  rw [shift_native,shift_native]
  let C := shiftModel e he F R y
  let A := shiftModel e he G RG x
  exact originalNativeLocality_limit S e (fun i => (he i).le) he
    (shiftArray e F y) (shiftArray e D y) (shiftArray e G x) (shiftArray e B x)
    (shift_formal e F D hD y) (shift_formal e G B hB x)
    C.bounds A.bounds (shiftModel e he D RD y).bounds (shiftModel e he B RB x).bounds
    U C.degree A.degree C.rows A.rows z loc

def frontRow (P : OriginalLocalPair S e (fun i => (he i).le)) : OriginalRowModel S e he P.F :=
  ⟨⟨P.hF,P.hFt⟩,P.p,P.hB⟩

def backRow (P : OriginalLocalPair S e (fun i => (he i).le)) : OriginalRowModel S e he P.G :=
  ⟨⟨P.hG,P.hGt⟩,P.q,P.hD⟩

theorem back_formal (P : OriginalLocalPair S e (fun i => (he i).le)) (i : ℕ)
    (u v : S.resolution.smooth) : ⟪(P.G i u:H),(v:H)⟫_ℂ = ⟪(u:H),(P.F i v:H)⟫_ℂ := by
  rw [← inner_conj_symm,← P.formal,inner_conj_symm]

#print axioms XuGap.NativeSchwartz.row_locality
#print axioms XuGap.NativeSchwartz.frontRow
#print axioms XuGap.NativeSchwartz.backRow
#print axioms XuGap.NativeSchwartz.back_formal
end XuGap.NativeSchwartz
