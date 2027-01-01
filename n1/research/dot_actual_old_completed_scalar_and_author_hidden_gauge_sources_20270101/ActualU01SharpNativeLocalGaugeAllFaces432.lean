import ActualU01SharpNativeVacuumFaceGenerators432
import SeaTranslations.Torus

/-! Literal original all-AP cubic-period local gauge energy
is the same on every positive physical plaquette. Only
generator translation and at most two genuine axis exchanges.
No arbitrary mark/source covariance assumption.
Source-only. -/
noncomputable section
namespace XuGap
open ActualFiniteSU2OverlapU01 ActualMicroscopicRowsU01 SeaTranslations

theorem actualU01SharpLocalGaugeEnergySite432
    (r:ActualU1FiniteRegulator)(η:ℝ)(z:ℂ)(i j:Fin 4)(x y:Site r.geometry.n):
    actualU01SharpLocalGaugeEnergyFunctional432 r (x,i,j) η z=
      actualU01SharpLocalGaugeEnergyFunctional432 r (y,i,j) η z:=
  on_torus (fun x=>actualU01SharpLocalGaugeEnergyFunctional432 r (x,i,j) η z)
    (fun x ν=>actualU01SharpObservableTranslated432 r η z ν (x,i,j)) x y

theorem actualU01SharpLocalGaugeEnergySwapOrIdentity432
    (r:ActualU1FiniteRegulator)(η:ℝ)(z:ℂ)(a b i j:Fin 4)(x:Site r.geometry.n):
    actualU01SharpLocalGaugeEnergyFunctional432 r (x,i,j) η z=
      actualU01SharpLocalGaugeEnergyFunctional432 r
        (x,Equiv.swap a b i,Equiv.swap a b j) η z:=by
  by_cases h:a=b
  · subst b
    simp
  · exact (actualU01SharpLocalGaugeEnergyExchange432 r η z h x i j).trans
      (actualU01SharpLocalGaugeEnergySite432 r η z _ _ _ x)

theorem actualU01SharpLocalGaugeEnergyAllFaces432
    (r:ActualU1FiniteRegulator)(η:ℝ)(z:ℂ)(i j a b:Fin 4)
    (h:i≠j)(hab:a≠b)(x y:Site r.geometry.n):
    actualU01SharpLocalGaugeEnergyFunctional432 r (x,i,j) η z=
      actualU01SharpLocalGaugeEnergyFunctional432 r (y,a,b) η z:=by
  let p:=Equiv.swap i a
  have hpa:p i=a:=Equiv.swap_apply_left i a
  have hpj:p j≠a:=by rw [←hpa]; exact p.injective.ne h.symm
  let q:=Equiv.swap (p j) b
  have hqj:q (p j)=b:=Equiv.swap_apply_left _ _
  have hqa:q a=a:=Equiv.swap_apply_of_ne_of_ne hpj.symm hab
  calc
    _=actualU01SharpLocalGaugeEnergyFunctional432 r (x,p i,p j) η z:=
      actualU01SharpLocalGaugeEnergySwapOrIdentity432 r η z i a i j x
    _=actualU01SharpLocalGaugeEnergyFunctional432 r (x,q (p i),q (p j)) η z:=
      actualU01SharpLocalGaugeEnergySwapOrIdentity432 r η z (p j) b (p i) (p j) x
    _=actualU01SharpLocalGaugeEnergyFunctional432 r (x,a,b) η z:=by rw [hpa,hqa,hqj]
    _=_:=actualU01SharpLocalGaugeEnergySite432 r η z a b x y

end XuGap
