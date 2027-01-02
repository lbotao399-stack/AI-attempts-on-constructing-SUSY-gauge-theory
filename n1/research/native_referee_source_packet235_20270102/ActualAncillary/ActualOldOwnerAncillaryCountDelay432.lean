import ActualOldOwnerPhysicalDetCount432
import ActualOldOwnerAncillaryAbsorb432

/-! Actual grouped physical determinant and frozen owner counts,
and one common delay of the original ancillary price. The
same per-owner label counts feed the literal generated owner
numerics. Source-only. -/
noncomputable section
namespace XuGap
open ActualGeneratedSeedGeometry851 ActualGeneratedOwnerModulus851
 ActualGeneratedAncillaryQueryCounts851 ActualSeedOwnerCardinality851
 ActualFiniteSU2OverlapU01 NativeSchwartz
open scoped BigOperators
variable {n m:ℕ}[NeZero n][NeZero m]
local instance : PseudoMetricSpace (NativeSite m):=nativeCoarseMetric m
variable {Seed:Type}[Fintype Seed]

def actualOldOwnerAuxPhysicalCount432 (L b Ninc:ℕ):ℝ:=
  (4*L^4*(Ninc*(2*b+1)^4):ℕ)

def actualOldOwnerAuxTagCount432 (b Ninc:ℕ):ℝ:=
  (5*(Ninc*(2*b+1)^4):ℕ)

theorem actualOldOwnerPhysicalAuxCounts432
    (sites:Seed→Finset (NativeSite m))(r:ℝ)(hr:1≤r)
    (C0:originalFullSeedComponent851 sites r)(b Ninc L:ℕ)(hL:0<L)(hn:n=L*m)
    (hb:500*r≤(b:ℝ))(hi:∀s,(sites s).card≤Ninc)(frozen:Finset (Link n)):
    ((generatedFrozenRows sites r C0 frozen
      (fun e=>nativeCenteredParent (m:=m) L e.1)).card:ℝ)≤
      actualOldOwnerAuxPhysicalCount432 L b Ninc*(nativeOwnerCount sites r C0:ℝ) ∧
    ((generatedDetRows sites r C0 (actualOldDetPhysicalAnchors432 (n:=n) (m:=m) L)).card:ℝ)≤
      actualOldOwnerAuxPhysicalCount432 L b Ninc*(nativeOwnerCount sites r C0:ℝ):=by
  constructor
  · have h:=actualGeneratedFrozenCount sites r C0 b Ninc L hL hn hb hi frozen
    unfold actualOldOwnerAuxPhysicalCount432
    exact_mod_cast (by simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h)
  · have h:=actualOldGeneratedPhysicalDetCount432 sites r hr C0 b Ninc L hL hn hb hi
    unfold actualOldOwnerAuxPhysicalCount432
    exact_mod_cast (by simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using h)

/-- Exact 4D ball price, actual 4L⁴ links and five likelihood
keys per site. b is the genuine integer owner ball 500r rounded
up; a polynomial upper B0*x² suffices at the original delay. -/
theorem actualOldOwnerAuxCountPolynomial432
    (L b Ninc:ℕ)(x B0:ℝ)(hx:1≤x)(hB:0≤B0)(hb:(b:ℝ)≤B0*x^2):
    actualOldOwnerAuxPhysicalCount432 L b Ninc≤
      (4*(L:ℝ)^4*Ninc*(2*B0+1)^4)*x^8 ∧
    actualOldOwnerAuxTagCount432 b Ninc≤
      (5*(Ninc:ℝ)*(2*B0+1)^4)*x^8:=by
  have hball:(2*(b:ℝ)+1)^4≤(2*B0+1)^4*x^8:=by
    have h:(2*(b:ℝ)+1)≤(2*B0+1)*x^2:=by nlinarith
    calc
      _≤((2*B0+1)*x^2)^4:=pow_le_pow_left₀ (by positivity) h _
      _=_:=by ring
  constructor
  · unfold actualOldOwnerAuxPhysicalCount432
    push_cast
    calc
      _≤4*(L:ℝ)^4*((Ninc:ℝ)*((2*B0+1)^4*x^8)):=by gcongr
      _=_:=by ring
  · unfold actualOldOwnerAuxTagCount432
    push_cast
    calc
      _≤5*((Ninc:ℝ)*((2*B0+1)^4*x^8)):=by gcongr
      _=_:=by ring

/-- Ancillary exponent bound exactly in the original hAbsorb fields.
No extra exponent per typed seed or chart. -/
theorem actualOldOwnerPhysicalAuxAbsorb432
    (L b Ninc:ℕ)(x B0 G P H0 g0 g t S βre c cS:ℝ)
    (hx:1≤x)(hB:0≤B0)(hb:(b:ℝ)≤B0*x^2)
    (hG:0≤G)(hP:0≤P)(hH:0≤H0)(hg0:0≤g0)(hGcap:G≤g0*x)
    (hg:0<g)(ht:t=g*S)(hβ:(1/2:ℝ)≤βre*g^2)(hc:0<c)(hcS:0<cS)
    (hlog:20≤Real.log x)
    (hSize:4*(g0*(4*(L:ℝ)^4*Ninc*(2*B0+1)^4)+
        P*(4*(L:ℝ)^4*Ninc*(2*B0+1)^4)+H0*(5*(Ninc:ℝ)*(2*B0+1)^4))/(c*cS^2)≤x)
    (hS:cS*Real.exp ((Real.log x)^2/4)≤S):
    G*actualOldOwnerAuxPhysicalCount432 L b Ninc+
      P*actualOldOwnerAuxPhysicalCount432 L b Ninc+
      H0*actualOldOwnerAuxTagCount432 b Ninc≤βre*c*t^2/2:=by
  let f0:=4*(L:ℝ)^4*Ninc*(2*B0+1)^4
  let t0:=5*(Ninc:ℝ)*(2*B0+1)^4
  let A:=g0*f0+P*f0+H0*t0
  have hCount:=actualOldOwnerAuxCountPolynomial432 L b Ninc x B0 hx hB hb
  have hPow:=actualOldOwnerAncillaryPolynomial432 x G P H0 _ _ _ g0 f0 f0 t0
    hx hG hP hH hg0 (by dsimp [f0]; positivity) (by dsimp [f0]; positivity) (by dsimp [t0]; positivity)
    hGcap hCount.1 hCount.1 hCount.2 (by unfold actualOldOwnerAuxPhysicalCount432; positivity) (by unfold actualOldOwnerAuxPhysicalCount432; positivity) (by unfold actualOldOwnerAuxTagCount432; positivity)
  have hDelay:=actualOldOwnerActualScaleAbsorb432 x S c cS A hx hc hcS
    (by dsimp [A,f0,t0]; positivity) hlog hSize hS
  exact actualOldOwnerAncillaryBetaAbsorb432 g t S βre c _ hg hc ht hβ (hPow.trans hDelay)

end XuGap
#print axioms XuGap.actualOldOwnerPhysicalAuxAbsorb432
