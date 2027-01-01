import OriginalActualCenteredCellLabelCount851
import OriginalActualStoredFaceSelectorPrice851
import Mathlib.Tactic

/-! All possible genuine original typed seed labels at a coarse
anchor: original stored fine oriented face with its own residue,
coarse noise bond, and coarse flag site. The actual chosen
profile set is a subset. This supplies the volume-independent
typed root/neighbor ball count in (12.10). -/
namespace XuGap.ActualTypedSeedBall851
open ActualFiniteSU2OverlapU01 ActualGeneratedSeedGeometry851
 ActualCenteredCellLabelCount851 ActualStoredFaceSelectorPrice851 ActualNativeFaceSelectorBall851
open scoped BigOperators
noncomputable section
variable {n m:ℕ}[NeZero n][NeZero m]

abbrev AllSeed (n m:ℕ):Type:=
  StoredFace (n:=n)⊕(ActualFiniteSU2OverlapU01.Link m⊕ActualFiniteSU2OverlapU01.Site m)

abbrev SeedDigit (L:ℕ):Type:=
  ((Fin 4→Fin L)×(Fin 4×Fin 4))⊕(Fin 4⊕Unit)

def seedCode (L:ℕ)(hL:0<L)(s:AllSeed n m):NativeSite m×SeedDigit L:=
  match s with
  | .inl p=>(nativeCenteredParent L p.1,.inl (nativeChildOffset L hL p.1,p.2))
  | .inr (.inl b)=>(anchor b.1,.inr (.inl b.2))
  | .inr (.inr x)=>(anchor x,.inr (.inr ()))

omit [NeZero n] [NeZero m] in theorem seedCodeInjective (L:ℕ)(hL:0<L)(hn:n=L*m):
    Function.Injective (seedCode (n:=n) (m:=m) L hL):=by
  intro s t h
  cases s with
  | inl p=>
    cases t with
    | inl q=>
      have ha:=congrArg Prod.fst h
      have hb:=congrArg Prod.snd h
      simp only [seedCode,Sum.inl.injEq,Prod.mk.injEq] at ha hb
      have hc:p.1=q.1:=nativeCenteredDigitInjective L hL hn (Prod.ext ha hb.1)
      exact congrArg Sum.inl (Prod.ext hc hb.2)
    | inr q=>cases q <;> exact (by simp [seedCode] at h)
  | inr p=>
    cases t with
    | inl q=>cases p <;> exact (by simp [seedCode] at h)
    | inr q=>
      cases p with
      | inl b=>
        cases q with
        | inl c=>
          have ha:=congrArg Prod.fst h
          have hb:=congrArg Prod.snd h
          simp only [seedCode,Sum.inr.injEq,Sum.inl.injEq] at ha hb
          exact congrArg Sum.inr (congrArg Sum.inl (Prod.ext (anchorInjective ha) hb))
        | inr c=>simp [seedCode] at h
      | inr x=>
        cases q with
        | inl c=>simp [seedCode] at h
        | inr y=>
          have ha:=congrArg Prod.fst h
          exact congrArg Sum.inr (congrArg Sum.inr (anchorInjective ha))

def possibleSeedAnchor (L:ℕ)(hL:0<L)(s:AllSeed n m):NativeSite m:=
  (seedCode L hL s).1

def possibleSeedBall (L:ℕ)(hL:0<L)(x:NativeSite m)(R:ℝ):Finset (AllSeed n m):=by
  classical exact Finset.univ.filter fun s=>(nativeSupDist x (possibleSeedAnchor L hL s):ℝ)≤R

omit [NeZero n] in theorem actualTypedSeedBallCount (L:ℕ)(hL:0<L)(hn:n=L*m)(x:NativeSite m)(R:ℝ)(hR:0≤R):
    ((possibleSeedBall (n:=n) L hL x R).card:ℝ)≤16*(16*L^4+5)*(1+R)^4:=by
  classical
  let b:=⌊R⌋₊
  let E:AllSeed n m↪NativeSite m×SeedDigit L:=⟨seedCode L hL,seedCodeInjective L hL hn⟩
  let A:=possibleSeedBall (n:=n) L hL x R
  have hsub:A.map E⊆(actualSiteBall b x).product Finset.univ:=by
    intro y hy
    obtain ⟨s,hs,rfl⟩:=Finset.mem_map.mp hy
    have hd:(nativeSupDist x (possibleSeedAnchor L hL s):ℝ)≤R:=(Finset.mem_filter.mp hs).2
    exact Finset.mem_product.mpr ⟨distInBall b _ _ (Nat.le_floor hd),Finset.mem_univ _⟩
  have hcard:Fintype.card (SeedDigit L)=16*L^4+5:=by simp [Fintype.card_pi];ring
  have hcount:A.card≤(2*b+1)^4*(16*L^4+5):=by
    rw [←Finset.card_map E]
    apply (Finset.card_le_card hsub).trans
    change ((actualSiteBall b x)×ˢ(Finset.univ:Finset (SeedDigit L))).card≤_
    rw [Finset.card_product,Finset.card_univ,hcard]
    exact Nat.mul_le_mul_right _ (ballCard b x)
  have hbr:(b:ℝ)≤R:=Nat.floor_le hR
  have h1:2*(b:ℝ)+1≤2*(1+R):=by linarith
  have h2:0≤2*(b:ℝ)+1:=by positivity
  have hc:(A.card:ℝ)≤(2*(b:ℝ)+1)^4*(16*(L:ℝ)^4+5):=by exact_mod_cast hcount
  calc
    _≤_:=hc
    _≤(2*(1+R))^4*(16*(L:ℝ)^4+5):=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h2 h1 4) (by positivity)
    _=_:=by ring

end
end XuGap.ActualTypedSeedBall851
#print axioms XuGap.ActualTypedSeedBall851.seedCodeInjective
#print axioms XuGap.ActualTypedSeedBall851.actualTypedSeedBallCount
