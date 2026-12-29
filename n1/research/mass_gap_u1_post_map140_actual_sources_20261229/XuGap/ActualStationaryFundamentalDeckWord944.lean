import XuGap.ActualStationaryFundamentalDeckCorrection944

/-! The original fundamental central correction is an ordered
signed-path cocycle, not an adjoint phase or a guessed endpoint sign.
Every step carries its literal positive raw SU2 link and deck shift;
negative steps invert the corrected forward link at its true base. -/
namespace XuGap.ActualStationaryFundamentalDeckWord944
open XuGap.ActualFiniteSU2OverlapU01 (SU2)
open XuGap.NativePTransitions947
open XuGap.ActualStationaryNativeColorDeck948
open XuGap.ActualStationaryFundamentalDeckCorrection944
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 4000

section GroupAlgebra
variable {G:Type*} [Group G]
theorem endpointInverse (a b u c v:G)
    (hc:Commute c v) (h:a*u*b⁻¹=c*v):
    b*u⁻¹*a⁻¹=c⁻¹*v⁻¹:=by
  calc
    _=(a*u*b⁻¹)⁻¹:=by group
    _=(c*v)⁻¹:=by rw [h]
    _=v⁻¹*c⁻¹:=mul_inv_rev _ _
    _=_:=hc.inv_inv.eq.symm

theorem endpointCompose (a b d u v:G):
    a*(u*v)*d⁻¹=(a*u*b⁻¹)*(b*v*d⁻¹):=by group

theorem centralCompose (c u v:G) (p q:ℤ) (hc:Commute c u):
    (c^p*u)*(c^q*v)=c^(p+q)*(u*v):=by
  calc
    _=c^p*(u*c^q)*v:=by group
    _=c^p*(c^q*u)*v:=by rw [←(hc.zpow_left q).eq]
    _=_:=by rw [_root_.zpow_add];group
end GroupAlgebra

structure DeckEdge where
  u:SU2
  w:Shift
  forward:Bool

def nextDeck (k:Shift) (e:DeckEdge):Shift:=if e.forward then k+e.w else k-e.w

def absorbed (e:DeckEdge):SU2:=if e.forward then e.u*gammaSU e.w else (e.u*gammaSU e.w)⁻¹

def physical (k:Shift) (e:DeckEdge):SU2:=
  if e.forward then gammaSU k*e.u*(gammaSU k)⁻¹
  else (gammaSU (k-e.w)*e.u*(gammaSU (k-e.w))⁻¹)⁻¹

def exponent (k:Shift) (e:DeckEdge):ℤ:=
  if e.forward then k 0*e.w 1 else -((k-e.w) 0*e.w 1)

theorem edge_endpoint (k:Shift) (e:DeckEdge):
    gammaSU k*absorbed e*(gammaSU (nextDeck k e))⁻¹=
      centerSU^(exponent k e)*physical k e:=by
  cases h:e.forward
  · have hk:k-e.w+e.w=k:=sub_add_cancel _ _
    have hh:=fundamentalGammaEndpoint (k-e.w) e.w e.u
    rw [hk] at hh
    simp only [absorbed,nextDeck,physical,exponent,h,Bool.false_eq_true,if_false]
    rw [zpow_neg]
    exact endpointInverse _ _ _ _ _ ((centerSU_commute _).zpow_left _) hh
  · simp only [absorbed,nextDeck,physical,exponent,h,if_true]
    exact fundamentalGammaEndpoint k e.w e.u

def finalDeck:Shift→List DeckEdge→Shift
 | k,[]=>k
 | k,e::l=>finalDeck (nextDeck k e) l

def absorbedWord:List DeckEdge→SU2
 | []=>1
 | e::l=>absorbed e*absorbedWord l

def physicalWord:Shift→List DeckEdge→SU2
 | _,[]=>1
 | k,e::l=>physical k e*physicalWord (nextDeck k e) l

def wordExponent:Shift→List DeckEdge→ℤ
 | _,[]=>0
 | k,e::l=>exponent k e+wordExponent (nextDeck k e) l

theorem word_endpoint (k:Shift) (l:List DeckEdge):
    gammaSU k*absorbedWord l*(gammaSU (finalDeck k l))⁻¹=
      centerSU^(wordExponent k l)*physicalWord k l:=by
  induction l generalizing k with
  | nil=>simp [absorbedWord,finalDeck,physicalWord,wordExponent]
  | cons e l ih=>
    simp only [absorbedWord,finalDeck,physicalWord,wordExponent]
    calc
      _=(gammaSU k*absorbed e*(gammaSU (nextDeck k e))⁻¹)*
        (gammaSU (nextDeck k e)*absorbedWord l*(gammaSU (finalDeck (nextDeck k e) l))⁻¹):=
        endpointCompose _ _ _ _ _
      _=(centerSU^(exponent k e)*physical k e)*
        (centerSU^(wordExponent (nextDeck k e) l)*physicalWord (nextDeck k e) l):=by rw [edge_endpoint,ih]
      _=centerSU^(exponent k e+wordExponent (nextDeck k e) l)*
        (physical k e*physicalWord (nextDeck k e) l):=
        centralCompose _ _ _ _ _ (centerSU_commute _)

end
end XuGap.ActualStationaryFundamentalDeckWord944
#print axioms XuGap.ActualStationaryFundamentalDeckWord944.edge_endpoint
#print axioms XuGap.ActualStationaryFundamentalDeckWord944.word_endpoint
