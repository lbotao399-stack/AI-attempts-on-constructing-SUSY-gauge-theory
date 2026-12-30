import Recovered.Cost

/-! No new loss of the decay rate in products on one magnetic configuration. -/
noncomputable section
namespace XuGap.MagneticGrid.Recovered
open scoped BigOperators Matrix
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open XuGap.NativeStationaryInheritanceWeight947
open XuGap.ActualStationaryGeneratedJets948
open XuGap.ActualStationaryTwoPhaseReality948
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℂ
local notation "Jt" => Jet (R := Mat)
variable {X Y U V H D Q Z : Jet (R := Matrix I I ℂ)} {a b c d e q : ℝ}

theorem price_mul (hq : 0 ≤ q) (hq' : q ≤ 1)
    (h : priced q X a) (k : priced q Y b) :
    priced q (mul X Y) (a*b) := by
  rcases h with ⟨u,v,w,hu,hv,hw,t,x,y,z⟩
  rcases k with ⟨r,s,l,hr,hs,hl,m,e,f,g⟩
  refine ⟨u*r,u*s+v*r,u*l+v*s+w*r,
    by positivity,by positivity,by positivity,?_,edges_mul hu hr x e,?_,?_⟩
  · have h₁ : 0 ≤ u+v+w := by positivity
    have h₂ : 0 ≤ r+s+l := by positivity
    apply le_trans _ (mul_le_mul t m h₂ (h₁.trans t))
    nlinarith only [mul_nonneg hv hl,mul_nonneg hw hs,mul_nonneg hw hl]
  · have u₁ := edges_mul hu (mul_nonneg hs hq) x f
    have u₂ := edges_mul (mul_nonneg hv hq) hr y e
    refine widen (edges_add u₁ u₂) ?_
    exact le_of_eq (by ring)
  have u₁ := edges_mul hu (mul_nonneg hl hq) x g
  have u₂ := edges_mul (mul_nonneg hv hq) (mul_nonneg hs hq) y f
  have u₃ := edges_mul (mul_nonneg hw hq) hr z e
  refine widen (edges_add (edges_add u₁ u₂) u₃) ?_
  nlinarith only [mul_le_of_le_one_right (show 0 ≤ v*s*q by positivity) hq']

theorem price_triple (hq : 0 ≤ q) (hq' : q ≤ 1)
    (h : priced q X a) (k : priced q Y b) (m : priced q U c) :
    priced q (triple X Y U) (a*b*c) :=
  price_mul hq hq' (price_mul hq hq' h k) m

def coarsePrice (a b c d : ℝ) := (1+a)*(b*c*d)*a

theorem price_coarse (hq : 0 ≤ q) (hq' : q ≤ 1)
    (x : priced q H a) (u : priced q U b) (v : priced q Q c) (w : priced q D d) :
    priced q (coarseOutput H U Q D) (coarsePrice a b c d) :=
  price_neg (price_triple hq hq' (price_sub (price_one _) x)
    (price_triple hq hq' u v w) x)

#print axioms XuGap.MagneticGrid.Recovered.price_mul
#print axioms XuGap.MagneticGrid.Recovered.price_triple
#print axioms XuGap.MagneticGrid.Recovered.coarsePrice
#print axioms XuGap.MagneticGrid.Recovered.price_coarse

end XuGap.MagneticGrid.Recovered
end
