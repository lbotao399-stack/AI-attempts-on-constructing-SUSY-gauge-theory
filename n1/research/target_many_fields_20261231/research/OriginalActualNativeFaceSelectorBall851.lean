import OriginalActualFailedSelectorWitnessPrice851
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Order.Floor.Ring

/-! Minimal native torus geometry of `ActualNativeTorusWeight`,
`ActualU03NativeConnectedCoverCard948` and `nativeSupDist851`,
with the true finite orientation slot (at most 16 choices). No
arbitrary metric-cardinality premise; restrict to actual face labels
by their injective anchor/orientation roster. -/
namespace XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators
noncomputable section
abbrev Site (n:ℕ):=Fin 4→ZMod n
abbrev Index:=Fin 4→ℤ
variable {n:ℕ} [NeZero n]
def torusShift (x:Site n)(r:Index):Site n:=fun i=>x i+(r i:ZMod n)

theorem existsRadius (x y:Site n):∃ b:ℕ,∃ r:Index,torusShift x r=y ∧ ∀ i,|r i|≤(b:ℤ):=by
  let r:Index:=fun i=>(y i-x i).val
  refine ⟨∑ i:Fin 4,(r i).natAbs,r,?_,?_⟩
  · funext i
    simp [torusShift,r]
  · intro i
    rw [←Int.natCast_natAbs]
    exact_mod_cast Finset.single_le_sum (fun j _=>Nat.zero_le ((r j).natAbs)) (Finset.mem_univ i)
def nativeSupDist (x y:Site n):ℕ:=by
  classical
  exact Nat.find (existsRadius x y)
theorem nativeSupSpec (x y:Site n):∃ r:Index,torusShift x r=y ∧ ∀ i,|r i|≤(nativeSupDist x y:ℤ):=by
  classical
  exact Nat.find_spec (existsRadius x y)
def actualBoxOffset (b:ℕ)(r:Fin 4→Fin (2*b+1)):Index:=fun i=>((r i).val:ℤ)-(b:ℤ)
def actualSiteBall (b:ℕ)(x:Site n):Finset (Site n):=
  Finset.univ.image (fun r:Fin 4→Fin (2*b+1)=>torusShift x (actualBoxOffset b r))

omit [NeZero n] in
theorem ballCard (b:ℕ)(x:Site n):(actualSiteBall b x).card≤(2*b+1)^4:=by
  classical
  unfold actualSiteBall
  calc
    _≤(Finset.univ:Finset (Fin 4→Fin (2*b+1))).card:=Finset.card_image_le
    _=_:=by simp [Fintype.card_pi]

omit [NeZero n] in
theorem shiftInBall (b:ℕ)(x:Site n)(r:Index)(hr:∀ i,|r i|≤(b:ℤ)):
    torusShift x r∈actualSiteBall b x:=by
  classical
  have h0(i:Fin 4):0≤r i+(b:ℤ):=by have h:=abs_le.mp (hr i); omega
  have hlt(i:Fin 4): (r i+(b:ℤ)).toNat<2*b+1:=by
    have h:=abs_le.mp (hr i)
    have he:Int.ofNat (r i+(b:ℤ)).toNat=r i+(b:ℤ):=Int.toNat_of_nonneg (h0 i)
    omega
  let a:Fin 4→Fin (2*b+1):=fun i=>⟨(r i+(b:ℤ)).toNat,hlt i⟩
  have he:actualBoxOffset b a=r:=by
    funext i
    change ((r i+(b:ℤ)).toNat:ℤ)-(b:ℤ)=r i
    rw [Int.toNat_of_nonneg (h0 i)]
    omega
  exact Finset.mem_image.mpr ⟨a,Finset.mem_univ _,by rw [he]⟩

theorem distInBall (b:ℕ)(x y:Site n)(h:nativeSupDist x y≤b):y∈actualSiteBall b x:=by
  obtain ⟨r,hr,hb⟩:=nativeSupSpec x y
  rw [←hr]
  exact shiftInBall b x r (fun i=>(hb i).trans (by exact_mod_cast h))

variable {F:Type} [Fintype F] [DecidableEq F]
/-- Actual physical face labels inject into anchor+ordered pair of axes.
No assertion that different orientations have distinct anchor sites. -/
def faceDist (anchor:F→Site n)(p q:F):ℝ:=nativeSupDist (anchor q) (anchor p)
omit [DecidableEq F] in
theorem faceBallCard (anchor:F→Site n)(orient:F→Fin 4×Fin 4)
    (hinj:Function.Injective (fun p:F=>(anchor p,orient p)))
    (z:F)(R:ℝ)(hR:0≤R):
    ((ActualFailedSelectorWitnessPrice851.ball (faceDist anchor) z R).card:ℝ)≤256*(1+R)^4:=by
  classical
  let b:=⌊R⌋₊
  let e:F↪Site n×(Fin 4×Fin 4):=⟨fun p=>(anchor p,orient p),hinj⟩
  let A:=ActualFailedSelectorWitnessPrice851.ball (faceDist anchor) z R
  have hsub:A.map e⊆(actualSiteBall b (anchor z)).product Finset.univ:=by
    intro y hy
    obtain ⟨p,hp,rfl⟩:=Finset.mem_map.mp hy
    have hd:((nativeSupDist (anchor z) (anchor p)):ℝ)≤R:=(Finset.mem_filter.mp hp).2
    have hn:nativeSupDist (anchor z) (anchor p)≤b:=Nat.le_floor hd
    exact Finset.mem_product.mpr ⟨distInBall b _ _ hn,Finset.mem_univ _⟩
  have hcount:A.card≤(2*b+1)^4*16:=by
    rw [←Finset.card_map e]
    apply (Finset.card_le_card hsub).trans
    change ((actualSiteBall b (anchor z)) ×ˢ (Finset.univ:Finset (Fin 4×Fin 4))).card≤_
    rw [Finset.card_product,Finset.card_univ]
    have hb:=ballCard b (anchor z)
    simpa using Nat.mul_le_mul_right 16 hb
  have hbR:(b:ℝ)≤R:=Nat.floor_le hR
  have h1:(2*(b:ℝ)+1)≤2*(1+R):=by linarith
  have h2:0≤2*(b:ℝ)+1:=by positivity
  have hc:(A.card:ℝ)≤(2*(b:ℝ)+1)^4*16:=by exact_mod_cast hcount
  calc
    _ ≤ (2*(b:ℝ)+1)^4*16:=hc
    _ ≤ (2*(1+R))^4*16:=mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h2 h1 4) (by norm_num)
    _ = _:=by ring

/-- Actual failed selector linear reserve with no independent hBall. -/
theorem actualFailedPrice (anchor:F→Site n)(orient:F→Fin 4×Fin 4)
    (hinj:Function.Injective (fun p:F=>(anchor p,orient p)))
    (t rsel:ℝ)(ht:0<t)(hs:0<rsel)(r:F→ℝ):
    t^2*((ActualFailedSelectorWitnessPrice851.failed t rsel (faceDist anchor) r).card:ℝ)≤
       256*256*(max 1 rsel)^4*t*∑ z∈ActualFailedSelectorWitnessPrice851.strong t r,r z:=by
  exact ActualFailedSelectorWitnessPrice851.failed_count_t2_price t rsel 256 ht hs (by norm_num)
    (faceDist anchor) (fun p z=>Nat.cast_nonneg _) r (faceBallCard anchor orient hinj)

end
end XuGap.ActualNativeFaceSelectorBall851
#print axioms XuGap.ActualNativeFaceSelectorBall851.nativeSupSpec
#print axioms XuGap.ActualNativeFaceSelectorBall851.ballCard
#print axioms XuGap.ActualNativeFaceSelectorBall851.shiftInBall
#print axioms XuGap.ActualNativeFaceSelectorBall851.faceBallCard
#print axioms XuGap.ActualNativeFaceSelectorBall851.actualFailedPrice
