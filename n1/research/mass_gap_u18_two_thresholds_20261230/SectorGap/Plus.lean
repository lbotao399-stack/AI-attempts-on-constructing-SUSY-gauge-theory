import SectorGap.Realization
import SectorGap.Calibration
import SectorGap.Orientation

/-!
# The named plus insertion

Massless A uses the exact bare plus field with its Z factor. The
ordinary mass comparison transports its separated words to residual
mass. On P one sublimit of the actual pair reads the square of the
same signal. Its lower bound determines the sign representatives.
-/

noncomputable section

open scoped InnerProductSpace
open MeasureTheory Filter Set GoT LatticeGap LatticeGap.Xi

namespace SectorGap

/-- All joint calculi see the same vacuum component of the named field. -/
def Signal (T : Theory) (V : T.L) (z : ℂ) : Prop :=
  ∃ m, PhysicalGap T m ∧ ∀ (K : T.U.Calculus) t, t ∈ Icc (0 : ℝ) m → ∀ h : Test,
    K.read ({p : E4 | p 0 ∈ Icc (0 : ℝ) t}.indicator 1) (T.field V h T.Ω : T.H) =
      (z * ∫ x, h x) • (T.Ω : T.H)

theorem signal_of_value {T : Theory} {V : T.L} {b z : ℂ}
    (g : ∃ m, PhysicalGap T m) (e : V = b • T.φ) (h : Value T z) :
    Signal T V (b * z) := by
  obtain ⟨m, gap⟩ := g
  refine ⟨m, gap, fun K t ht f => ?_⟩
  rw [gap.read K ht, e, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
    Submodule.coe_smul, inner_smul_right, h f, mul_assoc]

/-- All quantities use a single decomposition. The parameters at the
end can be fixed before selecting the subsequences. -/
def NamedLimit {P : Programme} (X : Auxiliary P) (s : Selection P.R) (p : Theory → Prop)
    (b : ℂ) (V : Label) (δ : ℝ) : Prop :=
  ∃ (S : (P.limit s).T.ShortDistance 6 6) (ξ : ℂ), RingAt (P.limit s).T S ξ ∧ ξ ≠ 0 ∧
    (ExtraGround (P.limit s).T ∧ ¬ MassGap (P.limit s).T) ∧
    FixedPlus X b V δ ∧ δ ≤ (b^2 * ξ).re ∧ PairRead X s (b^2 * ξ) ∧
    ∃ D : Decomposition (P.limit s).T, Decomposes D ∧ ∃ G,
      let v := family (P.limit s) D G
      IsLatticeLimit (P.R.sub s.p s.c s.hp s.hc) v ∧ Signed v p ξ ∧
      (∀ a, v.read a V = b • (v.T a).φ) ∧
      ∃ (z : v.Λ → ℂ) (σ : Label → Label) (A : Set v.Λ),
        MeasurableSet A ∧ (∀ᵐ a ∂v.μ, a ∈ A) ∧ (∀ W, OnSet v A W) ∧
        (∀ a ∈ A, InSector v σ a ∧ SYM (v.T a) ∧ p (v.T a) ∧
          Value (v.T a) (z a) ∧ z a ^ 2 = ξ ∧ Signal (v.T a) (v.read a V) (b * z a)) ∧
        Oriented v.μ A (fun a => b * z a) δ

variable {P : Programme} {X : Auxiliary P} {s : Selection P.R} {p : Theory → Prop}
    {b : ℂ} {V : Label} {δ : ℝ}

theorem SignedLimit.named (h : SignedLimit P s p) (k : FixedPlus X b V δ)
    (e : EnergyZero (P.limit s).T) : NamedLimit X s p b V δ := by
  obtain ⟨S,ξ,r,ne,ground,D,hd,G,lim,law⟩ := h
  let v := family (P.limit s) D G
  have eq : ∀ a, v.read a V = b • (v.T a).φ := fun _ => k.read s
  have low := (k.law s e S ξ r).1
  refine ⟨S,ξ,r,ne,ground,k,low,k.periodic s e r,D,hd,G,lim,law,eq,?_⟩
  obtain ⟨_,_,z,σ,A,m,full,onA,sec,a,ha,d,hD,_,opp,_,test⟩ := law
  refine ⟨z,σ,A,m,full,onA,?_,?_⟩
  · intro l hl
    obtain ⟨w,sym,pr,_,value,sq⟩ := sec l hl
    exact ⟨w,sym,pr,value,sq,signal_of_value w.physical (eq l) value⟩
  · have bal : Balanced v.μ z (z a) (z d) := test
    exact orient full (fun x hx => by rw [mul_pow,(sec x hx).2.2.2.2.2])
      k.pos low ha hD (by rw [opp,mul_neg]) (bal.scale b)

theorem NamedLimit.signed (h : NamedLimit X s p b V δ) : SignedLimit P s p := by
  obtain ⟨S,ξ,r,ne,ground,_,_,_,D,hd,G,lim,law,_⟩ := h
  exact ⟨S,ξ,r,ne,ground,D,hd,G,lim,law⟩

end SectorGap

#print axioms SectorGap.signal_of_value
#print axioms SectorGap.SignedLimit.named
#print axioms SectorGap.NamedLimit.signed
