import OriginalActualNativeFaceSelectorBall851

/-! True original affected/annular anchor count: native actual site
ball centered at ANY physical seed (not necessarily a face), then
union over genuine assigned seed labels. Physical face orientations
are distinct and bounded; no abstract metric-cardinality premise. -/
namespace XuGap.ActualOwnerAnchorCount851
open ActualNativeFaceSelectorBall851
open scoped BigOperators
noncomputable section
variable {n:ℕ}[NeZero n]
variable {F:Type}[Fintype F][DecidableEq F]

def anchoredFaceBall (anchor:F→Site n)(x:Site n)(R:ℝ):Finset F:=by
  classical exact Finset.univ.filter (fun p=>(nativeSupDist x (anchor p):ℝ)≤R)

omit [DecidableEq F] in
theorem arbitrarySeedFaceBall (anchor:F→Site n)(orient:F→Fin 4×Fin 4)
    (hinj:Function.Injective (fun p:F=>(anchor p,orient p)))
    (x:Site n)(R:ℝ)(hR:0≤R):
    ((anchoredFaceBall anchor x R).card:ℝ)≤256*(1+R)^4:=by
  classical
  let b:=⌊R⌋₊
  let e:F↪Site n×(Fin 4×Fin 4):=⟨fun p=>(anchor p,orient p),hinj⟩
  let A:=anchoredFaceBall anchor x R
  have hsub:A.map e⊆(actualSiteBall b x).product Finset.univ:=by
    intro y hy
    obtain ⟨p,hp,rfl⟩:=Finset.mem_map.mp hy
    have hd:((nativeSupDist x (anchor p)):ℝ)≤R:=(Finset.mem_filter.mp hp).2
    have hn:nativeSupDist x (anchor p)≤b:=Nat.le_floor hd
    exact Finset.mem_product.mpr ⟨distInBall b _ _ hn,Finset.mem_univ _⟩
  have hcount:A.card≤(2*b+1)^4*16:=by
    rw [←Finset.card_map e]
    apply (Finset.card_le_card hsub).trans
    change ((actualSiteBall b x) ×ˢ (Finset.univ:Finset (Fin 4×Fin 4))).card≤_
    rw [Finset.card_product,Finset.card_univ]
    have hb:=ballCard b x
    simpa using Nat.mul_le_mul_right 16 hb
  have hbR:(b:ℝ)≤R:=Nat.floor_le hR
  have h1:(2*(b:ℝ)+1)≤2*(1+R):=by linarith
  have h2:0≤2*(b:ℝ)+1:=by positivity
  have hc:(A.card:ℝ)≤(2*(b:ℝ)+1)^4*16:=by exact_mod_cast hcount
  calc
    _ ≤ (2*(b:ℝ)+1)^4*16:=hc
    _ ≤ (2*(1+R))^4*16:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h2 h1 4) (by norm_num)
    _ = _:=by ring

theorem actualAnchorOwnedCount {Seed:Type}(S:Finset Seed)(site:Seed→Site n)(A:Finset F)
    (anchor:F→Site n)(orient:F→Fin 4×Fin 4)(hinj:Function.Injective (fun p:F=>(anchor p,orient p)))
    (R:ℝ)(hR:0≤R)(hCover:∀ p∈A,∃ s∈S,(nativeSupDist (site s) (anchor p):ℝ)≤R):
    (A.card:ℝ)≤256*(1+R)^4*(S.card:ℝ):=by
  classical
  let B:=fun s:Seed=>anchoredFaceBall anchor (site s) R
  have hsub:A⊆S.biUnion B:=by
    intro p hp
    obtain ⟨s,hs,hd⟩:=hCover p hp
    exact Finset.mem_biUnion.mpr ⟨s,hs,by simp [B,anchoredFaceBall,hd]⟩
  have hcount:(A.card:ℝ)≤∑ s∈S,((B s).card:ℝ):=by
    exact_mod_cast (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  calc
    _≤∑ s∈S,((B s).card:ℝ):=hcount
    _≤∑ s∈S,256*(1+R)^4:=Finset.sum_le_sum (fun s _=>arbitrarySeedFaceBall anchor orient hinj (site s) R hR)
    _=_:=by simp [Finset.sum_const,nsmul_eq_mul,mul_comm]

end
end XuGap.ActualOwnerAnchorCount851
#print axioms XuGap.ActualOwnerAnchorCount851.arbitrarySeedFaceBall
#print axioms XuGap.ActualOwnerAnchorCount851.actualAnchorOwnedCount
