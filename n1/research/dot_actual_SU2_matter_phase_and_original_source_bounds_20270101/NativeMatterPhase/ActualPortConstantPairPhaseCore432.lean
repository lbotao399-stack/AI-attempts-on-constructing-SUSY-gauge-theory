import YM.CF.Brace.Ways
/-! At the actual SU(2) target port, pairM is constant. This removes the
reference path phase on all admitted endpoints. We use literal PairsB
openC diagonal-zero property (not exp phase only). -/
namespace Paper
open YM YM.CF YM.Lattice YM.CF.Lat YM.CF.Cube YM.CF.Dial YM.CF.Brace YM.CF.SU YM.CF.Fock YM.CF.Tulip YM.CF.Phase Finset
noncomputable section
set_option maxHeartbeats 500000

theorem actualPortPaltConstant432(N:Side)(x y:Stun N):palt x=palt y:=rfl
theorem actualPortPostCConstant432(N:Side)(x y:Stun N):postC x=postC y:=rfl
theorem actualPortConeConstant432(N:Side)(U:Bkg (More N))(x y:Stun N)(j:ℕ)(M:Tulip.Male):
    coneP j M U x=coneP j M U y:=rfl

theorem actualPortOpenCConstant432(N:Side)(U:Bkg (More N))(x y:Stun N)(j l:ℕ)(M:Tulip.Male):
    openC j l M U x y=openC j l M U x x:=rfl

theorem actualPortOpenCZero432{N:Side}{d:ℝ}{j l:ℕ}(M:Tulip.Male)
    (hP:PairsB j l d N M)(hd:0<d)(U:Bkg (More N))(x y:Stun N)(h:Gaze U x y d):
    openC j l M U x y=0:=by
  rw [actualPortOpenCConstant432]
  have hx:Gaze U x x d:=⟨h.gift,h.hi,h.hi,fun i=>by simpa using hd⟩
  exact (hP U x x hx).2.2.2 rfl

variable {m B:Side}{j l b n:ℕ}{e p d a w:ℝ}

theorem actualPortTorqueZero432(H:CoinG j l b n d a w)(G:Guide B e p d)
    (hm:b≤(CSide m B).val)(M:Tulip.Male)(U:Skin m B)(X:Sheen m B)
    (s:ArrayF m)(r:Zone)(q:Sq)(h:Foil m B e p r s X U)(hq:q∈zone r):
    torque j l n M m B U s X q=0:=by
  unfold torque
  apply Finset.sum_eq_zero
  intro i hi
  exact actualPortOpenCZero432 M (H.fresh _ hm M) H.posT U _ _
    (rail_g H G h hq i (Finset.mem_range.mp hi))

theorem actualPortLickZero432(H:CoinG j l b n d a w)(G:Guide B e p d)
    (hm:b≤(CSide m B).val)(M:Tulip.Male)(U:Skin m B)(hU:Guard U e)
    (X Y:Sheen m B)(hX:Slow U (hook X) p)(hY:Slow U (hook Y) p):
    lick j l n M m B U X Y=0:=by
  obtain ⟨v,hv⟩:=gets m B U X Y
  rw [priceHero H G hm hU hX hY hv,hero,antler,antler]
  rw [actualPortTorqueZero432 H G hm M U X _ {1} _ (att_dome hv.1 hU hX) (stick_in _ (mem_singleton_self 1)),
    actualPortTorqueZero432 H G hm M U Y _ {1} _ (att_dome hv.2 hU hY) (stick_in _ (mem_singleton_self 1)),sub_self]
end
end Paper
#print axioms Paper.actualPortPaltConstant432
#print axioms Paper.actualPortPostCConstant432
#print axioms Paper.actualPortConeConstant432
#print axioms Paper.actualPortOpenCZero432
#print axioms Paper.actualPortTorqueZero432
#print axioms Paper.actualPortLickZero432
