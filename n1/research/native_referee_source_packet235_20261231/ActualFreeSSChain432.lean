import ActualFreeSSPoint432
import FreeCovarianceExchange

/-! The actual six-chiral point formula separates into a
remote two-current chain and four local chains. The inner
current and outer current can each be regrouped as their
literal two-mate kernel; this is an algebraic equality on
strictly separated points before the compact integrations. -/
namespace ChargeCalibration
open GoT LatticeGap LatticeDag.FieldNodes LinearJets.RadialGaussian
open XuGap.ActualFiniteSU2OverlapU01 ActualSixChiralWickLite432
open scoped BigOperators Matrix
noncomputable section

def Scoef (ν α:Fin 4) (p:Fin 6) (a:Fin 4) : ℂ :=
  currentSCoeff ν α (lowPlaneAt p) a

def Cpair (p q:Fin 6) (z w:E4) : ℂ :=
  curvatureKernel (planeFirst p) (planeSecond p) (planeFirst q) (planeSecond q)
    (oldCoords (z-w))

def Xpair (a b:Fin 4) (z w:E4) : ℂ :=
  spinorKernel a b (oldCoords (z-w))

/-- Both current letters mate to the other current. -/
def remoteChain (ν μ:Fin 4) (z w:E4) : ℂ :=
  ∑ p:Fin 6,∑ q:Fin 6,∑ a:Fin 4,∑ b:Fin 4,
    Scoef ν 3 p a*Scoef μ 0 q b*Cpair p q z w*Xpair a b z w

/-- Inner S spinor mates to B1 at x, outer barS spinor to
B2 at y; their two F letters connect z and w. -/
def localChain (ν μ:Fin 4) (z w x y:E4) (β γ:Fin 4) : ℂ :=
  ∑ p:Fin 6,∑ q:Fin 6,∑ a:Fin 4,∑ b:Fin 4,
    Scoef ν 3 p a*Scoef μ 0 q b*Cpair p q z w*
      Xpair a γ z y*Xpair b β w x

def exteriorDet (x y:E4) : ℂ :=
  -Xpair 0 2 x y*Xpair 1 3 x y+Xpair 0 3 x y*Xpair 1 2 x y

theorem nestedSS_chain_point (ν μ:Fin 4) (z w x y:E4) :
    nestedSSpoint ν μ (![z,w]) (![x,y])=
      9*remoteChain ν μ z w*exteriorDet x y+
      3*(-localChain ν μ z w x y 0 2*Xpair 1 3 x y
         -localChain ν μ z w x y 1 3*Xpair 0 2 x y
         +localChain ν μ z w x y 0 3*Xpair 1 2 x y
         +localChain ν μ z w x y 1 2*Xpair 0 3 x y) := by
  rw [nestedSS_point_read]
  unfold nestedPointSum remoteChain localChain exteriorDet
  -- The exact chirality-zero rows allow extending the two
  -- spinor sums to Fin4 on the right, and the six-plane
  -- equivalence changes neither orientation nor coefficient.
  rw [←lowPlaneEquiv.sum_comp,←lowPlaneEquiv.sum_comp]
  simp [Scoef,lowPlaneEquiv,lowPlaneAt,nestedK,nestedSpin,nestedPositions,
    Cpair,Xpair,noLocal,singleLocal,nested_chiral_coeff_zero,
    Fin.sum_univ_four,Fin.sum_univ_two,←oldCoords_sub,
    Finset.sum_mul,Finset.mul_sum]
  ring

theorem Cpair_swap (p q:Fin 6) (z w:E4) (hne:z≠w) :
    Cpair p q z w=Cpair q p w z := by
  have h : oldCoords (z-w)≠0 := fun e=>hne
    (sub_eq_zero.mp (oldCoords_injective (by simpa using e)))
  unfold Cpair
  rw [curvature_swap _ _ _ _ _ h]
  rw [show oldCoords (w-z)= -oldCoords (z-w) from by
    funext μ; simp [oldCoords]; ring,curvature_even _ _ _ _ _ h]

/-- Outer-first regrouping, appropriate for f2 shell. Both
mate endpoints w and y are remote. -/
theorem localChain_outer (ν μ:Fin 4) (z w x y:E4) (β γ:Fin 4) :
    localChain ν μ z w x y β γ =
      ∑ q:Fin 6,∑ b:Fin 4,Scoef μ 0 q b*Xpair b β w x*
        physicalMateKernel w y (lowPlaneAt q) 3 γ ν z := by
  unfold localChain physicalMateKernel oldMateKernel Scoef Cpair Xpair lowPlaneAt
  simp_rw [←oldCoords_sub,Finset.mul_sum,Finset.sum_mul]
  simp [Finset.sum_comm,mul_assoc,mul_comm,mul_left_comm]

theorem remoteChain_outer (ν μ:Fin 4) (z w:E4) :
    remoteChain ν μ z w =
      ∑ q:Fin 6,∑ b:Fin 4,Scoef μ 0 q b*
        physicalMateKernel w w (lowPlaneAt q) 3 b ν z := by
  unfold remoteChain physicalMateKernel oldMateKernel Scoef Cpair Xpair lowPlaneAt
  simp_rw [←oldCoords_sub,Finset.mul_sum,Finset.sum_mul]
  simp [Finset.sum_comm,mul_assoc,mul_comm,mul_left_comm]

/-- Inner-first regrouping, appropriate for f1 shell. Exact
even covariance swap preserves the order of the two odd legs;
the Wick signs were already taken before regrouping. -/
theorem localChain_inner (ν μ:Fin 4) (z w x y:E4) (β γ:Fin 4)
    (hne:z≠w) :
    localChain ν μ z w x y β γ =
      ∑ p:Fin 6,∑ a:Fin 4,Scoef ν 3 p a*Xpair a γ z y*
        physicalMateKernel z x (lowPlaneAt p) 0 β μ w := by
  unfold localChain
  simp_rw [Cpair_swap _ _ z w hne]
  unfold physicalMateKernel oldMateKernel Scoef Cpair Xpair lowPlaneAt
  simp_rw [←oldCoords_sub,Finset.mul_sum,Finset.sum_mul]
  simp [Finset.sum_comm,mul_assoc,mul_comm,mul_left_comm]

/-- For the remote inner regrouping the X mate orientation is
reversed too. Graded exchange says X_ab(z−w)=−X_ba(w−z).
This explicit minus is irrelevant to zero flux, but must not
be silently dropped in the literal source. -/
theorem remoteChain_inner (ν μ:Fin 4) (z w:E4) (hne:z≠w) :
    remoteChain ν μ z w =
      -∑ p:Fin 6,∑ a:Fin 4,Scoef ν 3 p a*
        physicalMateKernel z z (lowPlaneAt p) 0 a μ w := by
  unfold remoteChain
  simp_rw [Cpair_swap _ _ z w hne]
  -- actual odd exchange of spinor covariance
  have hx:oldCoords (z-w)≠0 := fun e=>hne
    (sub_eq_zero.mp (oldCoords_injective (by simpa using e)))
  have hX(a b:Fin 4): Xpair a b z w = -Xpair b a w z := by
    unfold Xpair
    rw [show oldCoords (w-z)= -oldCoords (z-w) from by
      funext μ; simp [oldCoords]; ring]
    exact spinor_exchange a b _
  simp_rw [hX]
  unfold physicalMateKernel oldMateKernel Scoef Cpair Xpair lowPlaneAt
  simp_rw [←oldCoords_sub,Finset.mul_sum,Finset.sum_mul]
  simp [Finset.sum_comm,mul_assoc,mul_comm,mul_left_comm,Finset.sum_neg_distrib]

end
end ChargeCalibration

#print axioms ChargeCalibration.nestedSS_chain_point
#print axioms ChargeCalibration.localChain_outer
#print axioms ChargeCalibration.localChain_inner
#print axioms ChargeCalibration.remoteChain_inner
