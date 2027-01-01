import ActualPortRawFirstNativePf432
import ActualPortGrassmannOrientation432

/-! Undivided actual native first-male Berezin functional at the
unmarked source. Orientation is the same fixed exterior/Fock sign in
both the reference and actual quadratic, so it cancels exactly. No
nonzero physical Pfaffian assumption. -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Paige YM.CF.Peaks YM.CF.Phase YM.CF.Spire Matrix
open scoped InnerProductSpace
noncomputable section
set_option maxHeartbeats 800000
variable {B m L:Side}{j:ℕ}{ho:Odd L.val}{T:Script Male}{Y:Pricing j L ho T}{e:ℝ}

theorem actualPortBerezinPfRelative432 {n:Type*}[Fintype n][LinearOrder n]
    (A C:Op n)(z:ℂ)(h:pf A Finset.univ=pf C Finset.univ*z):
    actualPortBerezinLight432 (actualPortGrassGaussian432 A)=
      actualPortBerezinLight432 (actualPortGrassGaussian432 C)*z := by
  simp only [pf,actualPortFockGaussianTop432,mul_assoc] at h
  have hn:actualPortOrientationLight432 (n:=n)≠0:=by
    intro hz
    have hh:=actualPortOrientationSign432 (n:=n)
    rw [hz,zero_mul] at hh
    exact zero_ne_one hh
  exact mul_left_cancel₀ hn h

theorem actualPortRawFirstBerezin432(P:Grasp Y B e)(k:P.roundZ≤(CSide m B).val)
    (U:Skin m B)(hU:Guard U e)(X:Sheen m B)
    (ht:(spar j firstM U).trace=(Tset (CSide m B)).card):
    let N:=CSide m B
    let B0:=tickA N
    let P0:=spar j firstM U
    let C:=postC X
    let G:=B0-(1-B0)
    let D:=B0*P0+(1-B0)*(1-P0)
    actualPortBerezinLight432 (actualPortGrassGaussian432 (C*G*D))=
      actualPortBerezinLight432 (actualPortGrassGaussian432 (C*G))*
        star (inner ℂ (mateK N) (actualPortChangeMLight432 P U firstM)) := by
  dsimp only
  apply actualPortBerezinPfRelative432
  exact actualPortRawFirstNativePf432 P k U hU X ht
end
end Paper
#print axioms Paper.actualPortBerezinPfRelative432
#print axioms Paper.actualPortRawFirstBerezin432
