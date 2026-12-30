import OriginalActualWholeMatchingAggregate851
import XuGap.OriginalShortMandatoryHalo851
import Mathlib.Data.Finset.Union
import XuGap.OriginalSeedEnergyAllocation944
import XuGap.OriginalSelectedGaussianComponent944
import Mathlib.Data.Complex.Exponential
import Mathlib.Tactic
import XuGap.OriginalMarkedJoinedGaussianIntegral944
import XuGap.OriginalMarkedComplexCover944

/-! Original (11.1) actual full incident endpoint halo, generalizing the
single-site proof. Fine plaquette seeds use ALL projected vertices,
noise bonds both endpoints; output flag singleton. Physical labels own
one true component, with each mandatory and frozen product once. -/
namespace XuGap.NativeSchwartz
noncomputable section
open XuGap
open scoped BigOperators
variable {X Seed Label L : Type} [PseudoMetricSpace X] [Fintype X]
    [Fintype Seed] [Fintype Label] [DecidableEq Label] [DecidableEq L]

def originalFullSeedHalo851 (sites:Seed→Finset X) (r:ℝ) (s:Seed):Finset X := by
  classical
  exact Finset.univ.filter fun x=>∃ y∈sites s, dist x y≤500*r

def originalFullMandatoryNear851 (sites:Seed→Finset X) (r:ℝ)
    (kind:Label→OriginalShortMandatoryKind851) (anchors:Label→Finset X)
    (l:Label) (s:Seed) : Prop :=
  ∃ x∈anchors l,∃ y∈sites s,dist x y≤(kind l).radius*r

omit [Fintype Seed] [Fintype Label] [DecidableEq Label] [DecidableEq L] in
 theorem originalFullMandatoryReadInside851
    (sites:Seed→Finset X) (r:ℝ) (hr:0≤r) (kind:Label→OriginalShortMandatoryKind851)
    (anchors read:Label→Finset X)
    (hRead:∀ l x,x∈anchors l→∀ y,y∈read l→dist y x≤38*r)
    (l:Label)(s:Seed)(h:originalFullMandatoryNear851 sites r kind anchors l s):
    read l⊆originalFullSeedHalo851 sites r s:=by
  classical
  intro z hz
  obtain ⟨x,hx,y,hy,hxy⟩:=h
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _,y,hy,?_⟩
  have hk:=mul_le_mul_of_nonneg_right (originalShortMandatoryRadius851 (kind l)).2 hr
  linarith [dist_triangle z x y,hRead l x hx z hz]

omit [Fintype Seed] [Fintype Label] [DecidableEq Label] [DecidableEq L] in
 theorem originalFullMandatoryOwnerJoin851
    (sites:Seed→Finset X) (r:ℝ) (hr:0≤r) (kind:Label→OriginalShortMandatoryKind851)
    (anchors:Label→Finset X)
    (hDiam:∀ l x,x∈anchors l→∀ y,y∈anchors l→dist x y≤8*r)
    (l:Label)(s t:Seed)
    (hs:originalFullMandatoryNear851 sites r kind anchors l s)
    (ht:originalFullMandatoryNear851 sites r kind anchors l t):
    (mixedPackingGraph944 (originalFullSeedHalo851 sites r)).Reachable s t:=by
  classical
  by_cases he:s=t
  · rw [he]
  obtain ⟨x,hx,y,hy,hxy⟩:=hs
  obtain ⟨u,hu,v,hv,huv⟩:=ht
  have hk:=mul_le_mul_of_nonneg_right (originalShortMandatoryRadius851 (kind l)).2 hr
  have h1:x∈originalFullSeedHalo851 sites r s := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,y,hy,by linarith⟩
  have h2:x∈originalFullSeedHalo851 sites r t := by
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _,v,hv,by linarith [dist_triangle x u v,hDiam l x hx u hu]⟩
  have ha:(mixedPackingGraph944 (originalFullSeedHalo851 sites r)).Adj s t:=
    ⟨he,fun hd=>(Finset.disjoint_left.mp hd) h1 h2⟩
  exact ha.reachable

abbrev originalFullSeedComponent851 (sites:Seed→Finset X)(r:ℝ):Type:=
  (mixedPackingGraph944 (originalFullSeedHalo851 sites r)).ConnectedComponent
local instance (sites:Seed→Finset X)(r:ℝ):DecidableEq (originalFullSeedComponent851 sites r):=Classical.decEq _
def originalFullSeedOwner851 (sites:Seed→Finset X)(r:ℝ)(s:Seed):originalFullSeedComponent851 sites r:=
  (mixedPackingGraph944 (originalFullSeedHalo851 sites r)).connectedComponentMk s

def originalFullMandatoryQueries851 (sites:Seed→Finset X)(r:ℝ)
    (kind:Label→OriginalShortMandatoryKind851)(anchors:Label→Finset X)
    (c:originalFullSeedComponent851 sites r):Finset Label:=by
  classical
  exact Finset.univ.filter fun l=>∃ s,originalFullSeedOwner851 sites r s=c ∧
    originalFullMandatoryNear851 sites r kind anchors l s

def originalFullMandatoryAll851 (sites:Seed→Finset X)(r:ℝ)
    (kind:Label→OriginalShortMandatoryKind851)(anchors:Label→Finset X):Finset Label:=by
  classical
  exact Finset.univ.filter fun l=>∃ s,originalFullMandatoryNear851 sites r kind anchors l s

omit [DecidableEq Label] [DecidableEq L] in
 theorem originalFullMandatoryQueryMem851 (sites:Seed→Finset X)(r:ℝ)
    (kind:Label→OriginalShortMandatoryKind851)(anchors:Label→Finset X)
    (c:originalFullSeedComponent851 sites r)(l:Label):
    l∈originalFullMandatoryQueries851 sites r kind anchors c ↔
      ∃ s,originalFullSeedOwner851 sites r s=c ∧ originalFullMandatoryNear851 sites r kind anchors l s:=by
  classical
  simp [originalFullMandatoryQueries851]

omit [DecidableEq Label] [DecidableEq L] in
 theorem originalFullMandatoryQueriesDisjoint851 (sites:Seed→Finset X)(r:ℝ)(hr:0≤r)
    (kind:Label→OriginalShortMandatoryKind851)(anchors:Label→Finset X)
    (hDiam:∀ l x,x∈anchors l→∀ y,y∈anchors l→dist x y≤8*r)
    (c d:originalFullSeedComponent851 sites r)(hcd:c≠d):
    Disjoint (originalFullMandatoryQueries851 sites r kind anchors c)
      (originalFullMandatoryQueries851 sites r kind anchors d):=by
  classical
  rw [Finset.disjoint_left]
  intro l hl hd
  obtain ⟨s,hs,hn⟩:=(originalFullMandatoryQueryMem851 sites r kind anchors c l).mp hl
  obtain ⟨t,ht,hn'⟩:=(originalFullMandatoryQueryMem851 sites r kind anchors d l).mp hd
  have he:originalFullSeedOwner851 sites r s=originalFullSeedOwner851 sites r t:=
    SimpleGraph.ConnectedComponent.eq.mpr (originalFullMandatoryOwnerJoin851 sites r hr kind anchors hDiam l s t hn hn')
  exact hcd (hs.symm.trans (he.trans ht))

omit [DecidableEq L] in
 theorem originalFullMandatoryGeneratorUnion851 (sites:Seed→Finset X)(r:ℝ)
    (kind:Label→OriginalShortMandatoryKind851)(anchors:Label→Finset X):
    (Finset.univ.image (originalFullSeedOwner851 sites r)).biUnion
      (originalFullMandatoryQueries851 sites r kind anchors)=originalFullMandatoryAll851 sites r kind anchors:=by
  classical
  ext l
  simp only [Finset.mem_biUnion,Finset.mem_image,Finset.mem_univ,true_and,
    originalFullMandatoryQueryMem851,originalFullMandatoryAll851,Finset.mem_filter]
  constructor
  · rintro ⟨c,_,s,_,hs⟩
    exact ⟨s,hs⟩
  · rintro ⟨s,hs⟩
    exact ⟨originalFullSeedOwner851 sites r s,⟨s,rfl⟩,s,rfl,hs⟩

omit [DecidableEq L] in
 theorem originalFullMandatoryGeneratorProduct851 {M:Type*}[CommMonoid M]
    (sites:Seed→Finset X)(r:ℝ)(hr:0≤r)(kind:Label→OriginalShortMandatoryKind851)
    (anchors:Label→Finset X)(hDiam:∀ l x,x∈anchors l→∀ y,y∈anchors l→dist x y≤8*r)
    (F:Label→M):
    (∏ c∈Finset.univ.image (originalFullSeedOwner851 sites r),
      ∏ l∈originalFullMandatoryQueries851 sites r kind anchors c,F l)=
      ∏ l∈originalFullMandatoryAll851 sites r kind anchors,F l:=by
  classical
  rw [←originalFullMandatoryGeneratorUnion851 sites r kind anchors]
  symm
  apply Finset.prod_biUnion
  intro a ha b hb h
  exact originalFullMandatoryQueriesDisjoint851 sites r hr kind anchors hDiam a b h

/-- Original frozen normalization factor s_g^-1 is indexed by the
actual inactive fine link, with its projected physical position in
the assigned seed component. This is separate from other numerical
halo-radius factors. Multiple fine links at a site remain distinct. -/
def originalFullFrozenFor851 {L2:Type}
    (sites:Seed→Finset X)(r:ℝ)(frozen:Finset L2)(site:L2→X)
    (c:originalFullSeedComponent851 sites r):Finset L2:=by
  classical
  exact frozen.filter fun l=>∃ s,originalFullSeedOwner851 sites r s=c ∧
    site l∈originalFullSeedHalo851 sites r s
omit [Fintype Label] [DecidableEq Label] [DecidableEq L] in
theorem originalFullFrozenForDisjoint851 {L2:Type}
    (sites:Seed→Finset X)(r:ℝ)(frozen:Finset L2)(site:L2→X)
    (c d:originalFullSeedComponent851 sites r)(h:c≠d):
    Disjoint (originalFullFrozenFor851 sites r frozen site c)
      (originalFullFrozenFor851 sites r frozen site d):=by
  classical
  rw [Finset.disjoint_left]
  intro l hc hd
  obtain ⟨_,s,hs,hxs⟩:=(Finset.mem_filter.mp (show l∈frozen.filter _ from hc))
  obtain ⟨_,t,ht,hxt⟩:=(Finset.mem_filter.mp (show l∈frozen.filter _ from hd))
  have he:originalFullSeedOwner851 sites r s=originalFullSeedOwner851 sites r t:=by
    by_cases hn:s=t
    · rw [hn]
    apply SimpleGraph.ConnectedComponent.eq.mpr
    have ha:(mixedPackingGraph944 (originalFullSeedHalo851 sites r)).Adj s t:=
      ⟨hn,fun hd=>(Finset.disjoint_left.mp hd) hxs hxt⟩
    exact ha.reachable
  exact h (hs.symm.trans (he.trans ht))
omit [Fintype Label] [DecidableEq Label] [DecidableEq L] in
/-- Every literal frozen link belongs to one true seed-component
halo by original sector geometry. Its deficit is extracted once. -/
theorem originalFullFrozenGeneratorUnion851 {L2:Type}[DecidableEq L2]
    (sites:Seed→Finset X)(r:ℝ)(frozen:Finset L2)(site:L2→X)
    (hF:∀ l∈frozen,∃ s,site l∈originalFullSeedHalo851 sites r s):
    (Finset.univ.image (originalFullSeedOwner851 sites r)).biUnion
      (originalFullFrozenFor851 sites r frozen site)=frozen:=by
  classical
  ext l
  constructor
  · intro h
    obtain ⟨c,_,hc⟩:=Finset.mem_biUnion.mp h
    exact (Finset.mem_filter.mp (show l∈frozen.filter _ from hc)).1
  · intro h
    obtain ⟨s,hs⟩:=hF l h
    apply Finset.mem_biUnion.mpr
    refine ⟨originalFullSeedOwner851 sites r s,Finset.mem_image.mpr ⟨s,Finset.mem_univ s,rfl⟩,?_⟩
    change l∈frozen.filter _
    exact Finset.mem_filter.mpr ⟨h,s,rfl,hs⟩
omit [Fintype Label] [DecidableEq Label] [DecidableEq L] in
theorem originalFullFrozenGeneratorProduct851 {L2 M:Type}[DecidableEq L2][CommMonoid M]
    (sites:Seed→Finset X)(r:ℝ)(frozen:Finset L2)(site:L2→X)
    (hF:∀ l∈frozen,∃ s,site l∈originalFullSeedHalo851 sites r s)(F:L2→M):
    (∏ c∈Finset.univ.image (originalFullSeedOwner851 sites r),
       ∏ l∈originalFullFrozenFor851 sites r frozen site c,F l)=∏ l∈frozen,F l:=by
  classical
  calc
    _=∏ l∈(Finset.univ.image (originalFullSeedOwner851 sites r)).biUnion
        (originalFullFrozenFor851 sites r frozen site),F l:=by
      symm
      apply Finset.prod_biUnion
      intro a ha b hb h
      exact originalFullFrozenForDisjoint851 sites r frozen site a b h
    _=_:=by rw [originalFullFrozenGeneratorUnion851 sites r frozen site hF]

#print axioms originalFullFrozenGeneratorProduct851
#print axioms originalFullMandatoryReadInside851
#print axioms originalFullMandatoryOwnerJoin851
#print axioms originalFullMandatoryQueriesDisjoint851
#print axioms originalFullMandatoryGeneratorProduct851
end
end XuGap.NativeSchwartz

/-! Literal actual compulsory query roster, not arbitrary chosen owner
partition. The full signed coefficient uses each generated owner query
once and actual selected optional ratio indices. The rare support is an
actual implication on the selected raw variant, not an added event. -/
noncomputable section
namespace XuGap.NativeSchwartz
open scoped BigOperators ENNReal
open Finset MeasureTheory Set
open XuGap
variable {X Seed Label L γ ι κ χ : Type} [PseudoMetricSpace X] [Fintype X]
  [Fintype Seed] [Fintype Label] [DecidableEq Label] [DecidableEq L] [Fintype γ] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [Fintype χ]
local instance (sites:Seed→Finset X)(r:ℝ):DecidableEq (originalFullSeedComponent851 sites r):=Classical.decEq _

/-- True complete selected finite payload before integration, with actual
mandatory queries generated by the original typed halo; optional `base`
is the remaining selected occurrence list excluding compulsory frozen factors, and
signed matching. `score` may be one genuine derivative placement. -/
def originalFullSelectedActualPayload851
    (sites : Seed→Finset X) (r : ℝ) (kind : Label→OriginalShortMandatoryKind851)
    (anchors : Label→Finset X) (mandatory : Label→(ι→ℝ)→ℂ)
    (frozen : Finset L) (frozenFactor : L→(ι→ℝ)→ℂ)
    (ratio : γ→(ι→ℝ)→ℂ) (base score : (ι→ℝ)→ℂ) (z : ι→ℝ) : ℂ :=
    ((∏ l ∈ originalFullMandatoryAll851 sites r kind anchors, mandatory l z) *
      (∏ l∈frozen, frozenFactor l z)) * (∏ g, ratio g z) * base z * score z

omit [Fintype ι] [DecidableEq ι] in
/-- Exact physical sector owner product envelope, before (12.9); the
owner primitive estimate is on the full compulsory product (11.5).
No independent `henv` assumption is made for the signed payload. -/
theorem originalFullSelectedActualPayloadEnvelope851
    (sites : Seed→Finset X) (r : ℝ) (hr : 0≤r) (kind : Label→OriginalShortMandatoryKind851)
    (anchors : Label→Finset X)
    (hdiam : ∀ l x,x∈anchors l→∀ y,y∈anchors l→dist x y≤8*r)
    (mandatory : Label→(ι→ℝ)→ℂ)
    (frozen : Finset L) (site : L→X) (frozenFactor : L→(ι→ℝ)→ℂ)
    (hfrozen : ∀ l∈frozen, ∃ s, site l∈originalFullSeedHalo851 sites r s)
    (ratio : γ→(ι→ℝ)→ℂ)
    (base score : (ι→ℝ)→ℂ)
    (ownerPrice : originalFullSeedComponent851 sites r→ℝ)
    (F : γ→(ι→ℝ)→ℝ) (P : (ι→ℝ)→ℝ) (B₀ : ℝ)
    (howner0 : ∀ c,0≤ownerPrice c) (hF0 : ∀ g z,0≤F g z)
    (_hP0 : ∀ z,0≤P z) (hB₀ : 0≤B₀)
    (howner : ∀ c z, ‖(∏ l ∈ originalFullMandatoryQueries851 sites r kind anchors c, mandatory l z) *
      (∏ l ∈ originalFullFrozenFor851 sites r frozen site c, frozenFactor l z)‖≤ownerPrice c)
    (hratio : ∀ g z,‖ratio g z‖≤F g z) (hbase : ∀ z,‖base z‖≤B₀)
    (hscore : ∀ z,‖score z‖≤P z)
    (e : κ×χ↪ι) (R : ℝ)
    (hrare : ∀ z, ¬ (∀ j:κ,R^2≤∑ c:χ,(z (e (j,c)))^2) → base z=0)
    (z : ι→ℝ) :
    let B := (∏ c∈Finset.univ.image (originalFullSeedOwner851 sites r),ownerPrice c)*B₀
    ENNReal.ofReal ‖originalFullSelectedActualPayload851 sites r kind anchors mandatory frozen frozenFactor ratio base score z‖ ≤
      ENNReal.ofReal (B*(∏ g,F g z)*P z)*
      ({z:ι→ℝ|∀ j:κ,R^2≤∑ c:χ,(z (e (j,c)))^2}.indicator (fun _=>1) z) := by
  classical
  intro B
  by_cases he : ∀ j:κ,R^2≤∑ c:χ,(z (e (j,c)))^2
  · have hown : ‖(∏ l ∈ originalFullMandatoryAll851 sites r kind anchors, mandatory l z) *
        (∏ l∈frozen,frozenFactor l z)‖ ≤
        ∏ c∈Finset.univ.image (originalFullSeedOwner851 sites r),ownerPrice c := by
      rw [←originalFullMandatoryGeneratorProduct851 sites r hr kind anchors hdiam (fun l=>mandatory l z),
        ←originalFullFrozenGeneratorProduct851 sites r frozen site hfrozen (fun l=>frozenFactor l z),
        ←Finset.prod_mul_distrib,norm_prod]
      exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun c _=>howner c z)
    have hrat : ‖∏ g,ratio g z‖≤∏ g,F g z := by
      rw [norm_prod]
      exact Finset.prod_le_prod (fun _ _=>norm_nonneg _) (fun g _=>hratio g z)
    have hfprod : 0≤∏ g,F g z := Finset.prod_nonneg fun g _=>hF0 g z
    have hownprod : 0≤∏ c∈Finset.univ.image (originalFullSeedOwner851 sites r),ownerPrice c :=
      Finset.prod_nonneg fun c _=>howner0 c
    simp only [Set.indicator_of_mem (show z∈{z:ι→ℝ|∀ j:κ,R^2≤∑ c:χ,(z (e (j,c)))^2} from he),mul_one]
    apply ENNReal.ofReal_le_ofReal
    unfold originalFullSelectedActualPayload851
    simp only [norm_mul]
    calc
      _ ≤ (((∏ c∈Finset.univ.image (originalFullSeedOwner851 sites r),ownerPrice c)*(∏ g,F g z))*B₀)*P z := by
        rw [norm_mul] at hown
        have hA := mul_le_mul hown hrat (norm_nonneg _) hownprod
        have hB := mul_le_mul hA (hbase z) (norm_nonneg _) (mul_nonneg hownprod hfprod)
        exact mul_le_mul hB (hscore z) (norm_nonneg _) (mul_nonneg (mul_nonneg hownprod hfprod) hB₀)
      _= B*(∏ g,F g z)*P z := by dsimp [B]; ring
  · simp [originalFullSelectedActualPayload851,hrare z he]

#print axioms originalFullSelectedActualPayloadEnvelope851
end XuGap.NativeSchwartz

/-! Original (11.5) quantitative compulsory owner price on its literal
mandatory and frozen query lists. Energy rows share the same β and
true six-family affine-subtracted scalar values; the original geometric
seed-energy allocation is used before including the annular loss.
Other compulsory factors and frozen deficits cost one positive owner
price, not one independent rare event. -/
noncomputable section
namespace XuGap.NativeSchwartz
open scoped BigOperators
open Finset XuGap
variable {X Seed Label L : Type} [PseudoMetricSpace X] [Fintype X]
  [Fintype Seed] [Fintype Label] [DecidableEq Label]
local instance (sites:Seed→Finset X)(r:ℝ):DecidableEq (originalFullSeedComponent851 sites r):=Classical.decEq _

/-- Actual energy channels are the raw action and its selected affine
subtraction. The sign and physical channel weights are in E(l). -/
def originalFullSelectedEnergyKind851 : OriginalShortMandatoryKind851→Bool
  | .residualAction | .affineRow => true
  | _ => false

def originalFullCompulsoryOwnerEnergyRows851 (sites : Seed→Finset X) (r : ℝ)
    (kind : Label→OriginalShortMandatoryKind851) (anchors : Label→Finset X)
    (owner : originalFullSeedComponent851 sites r) : Finset Label :=
  (originalFullMandatoryQueries851 sites r kind anchors owner).filter
    (fun l=> originalFullSelectedEnergyKind851 (kind l))

def originalFullCompulsoryOwnerRestRows851 (sites : Seed→Finset X) (r : ℝ)
    (kind : Label→OriginalShortMandatoryKind851) (anchors : Label→Finset X)
    (owner : originalFullSeedComponent851 sites r) : Finset Label :=
  (originalFullMandatoryQueries851 sites r kind anchors owner).filter
    (fun l=> ¬originalFullSelectedEnergyKind851 (kind l))

/-- Literal factor for each generated physical label before integration. -/
def originalFullCompulsoryOwnerFactor851 (kind : Label→OriginalShortMandatoryKind851)
    (β : ℂ) (E : Label→ℝ) (rest : Label→ℂ) (l : Label) : ℂ :=
  if originalFullSelectedEnergyKind851 (kind l) then Complex.exp (-β*(E l:ℂ)) else rest l

/-- Exact complex norm of the energy product and the original remaining
mandatory/frozen functions, each actual label once. -/
theorem originalFullCompulsoryOwnerProductNorm851 (sites : Seed→Finset X) (r : ℝ)
    (kind : Label→OriginalShortMandatoryKind851) (anchors : Label→Finset X)
    (owner : originalFullSeedComponent851 sites r) (β : ℂ)
    (E : Label→ℝ) (rest : Label→ℂ) (frozen : Finset L) (site : L→X) (frozenFactor : L→ℂ) :
    ‖(∏ l∈originalFullMandatoryQueries851 sites r kind anchors owner,
         originalFullCompulsoryOwnerFactor851 kind β E rest l)*
       (∏ l∈originalFullFrozenFor851 sites r frozen site owner,frozenFactor l)‖ =
      Real.exp (-β.re*(∑ l∈originalFullCompulsoryOwnerEnergyRows851 sites r kind anchors owner,E l)) *
      (‖∏ l∈originalFullCompulsoryOwnerRestRows851 sites r kind anchors owner,rest l‖ *
       ‖∏ l∈originalFullFrozenFor851 sites r frozen site owner,frozenFactor l‖) := by
  classical
  let A := originalFullCompulsoryOwnerEnergyRows851 sites r kind anchors owner
  let B := originalFullCompulsoryOwnerRestRows851 sites r kind anchors owner
  let S := originalFullMandatoryQueries851 sites r kind anchors owner
  have hd : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro l hl hb
    exact (Finset.mem_filter.mp hb).2 (Finset.mem_filter.mp hl).2
  have hu : A∪B=S := by
    ext l
    simp only [A,B,S,originalFullCompulsoryOwnerEnergyRows851,originalFullCompulsoryOwnerRestRows851,
      Finset.mem_union,Finset.mem_filter]
    tauto
  have hA : ∏ l∈A, originalFullCompulsoryOwnerFactor851 kind β E rest l =
      ∏ l∈A, Complex.exp (-β*(E l:ℂ)) := by
    apply Finset.prod_congr rfl
    intro l hl
    simp [originalFullCompulsoryOwnerFactor851,(Finset.mem_filter.mp hl).2]
  have hB : ∏ l∈B, originalFullCompulsoryOwnerFactor851 kind β E rest l =
      ∏ l∈B,rest l := by
    apply Finset.prod_congr rfl
    intro l hl
    simp [originalFullCompulsoryOwnerFactor851,(Finset.mem_filter.mp hl).2]
  change ‖(∏ l∈S,originalFullCompulsoryOwnerFactor851 kind β E rest l)*
    (∏ l∈originalFullFrozenFor851 sites r frozen site owner,frozenFactor l)‖ = _
  rw [←hu,Finset.prod_union hd,hA,hB,←Complex.exp_sum,←Finset.mul_sum,norm_mul,norm_mul,Complex.norm_exp]
  rw [←Complex.ofReal_sum]
  simp [A,B,mul_assoc,Complex.mul_re]

/-- Actual numerical howner, with the original inner seed energy
allocation and one annular loss and one remaining owner log price.
All scalar input values belong to one literal owner product above. -/
theorem originalFullCompulsoryOwnerPrice851 (sites : Seed→Finset X) (r : ℝ)
    (kind : Label→OriginalShortMandatoryKind851) (anchors : Label→Finset X)
    (owner : originalFullSeedComponent851 sites r) (β : ℂ) (hβ : 0≤β.re)
    (E : Label→ℝ) (rest : Label→ℂ) (frozen : Finset L) (site : L→X) (frozenFactor : L→ℂ)
    (m h p q J : ℕ) (hm : h≤m) (hq : q≤J*(p+h))
    (t T α b γ C δ c Ein annulus overhead : ℝ)
    (ht : 0<t) (hc : 0≤c) (ha : c≤α) (hg : c*(J:ℝ)≤γ)
    (hb : (c+C+c*(J:ℝ))*t≤b*T)
    (hInner : α*t^2*((m:ℝ)-(h:ℝ))+b*t*T*(h:ℝ)+γ*t^2*(p:ℝ)-
      C*t^2*(h:ℝ)-δ*t^2*((m:ℝ)+(q:ℝ)) ≤ Ein)
    (hEnergy : Ein-annulus ≤ ∑ l∈originalFullCompulsoryOwnerEnergyRows851 sites r kind anchors owner,E l)
    (hOverhead : ‖∏ l∈originalFullCompulsoryOwnerRestRows851 sites r kind anchors owner,rest l‖ *
      ‖∏ l∈originalFullFrozenFor851 sites r frozen site owner,frozenFactor l‖ ≤ Real.exp overhead) :
    ‖(∏ l∈originalFullMandatoryQueries851 sites r kind anchors owner,
         originalFullCompulsoryOwnerFactor851 kind β E rest l)*
       (∏ l∈originalFullFrozenFor851 sites r frozen site owner,frozenFactor l)‖ ≤
      Real.exp (-β.re*((c-δ)*t^2*((m:ℝ)+(q:ℝ))-annulus)+overhead) := by
  rw [originalFullCompulsoryOwnerProductNorm851]
  have hseed:=originalSeedEnergyAllocation944 m h p q J hm hq t T α b γ C δ c Ein ht hc ha hg hb hInner
  have hE : (c-δ)*t^2*((m:ℝ)+(q:ℝ))-annulus≤_ := (sub_le_sub_right hseed annulus).trans hEnergy
  rw [Real.exp_add]
  apply mul_le_mul (Real.exp_le_exp.mpr ?_) hOverhead (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (Real.exp_nonneg _)
  exact mul_le_mul_of_nonpos_left hE (neg_nonpos.mpr hβ)

#print axioms originalFullCompulsoryOwnerProductNorm851
#print axioms originalFullCompulsoryOwnerPrice851
end XuGap.NativeSchwartz
end

/-! The complete signed coefficient is integrated in the same selected
coordinates as the real majorant in (12.9). The coefficient contains
all compulsory fields, tags, scores, and marked occurrences; its
pointwise majorant is an explicit remaining physical source input. -/
namespace XuGap
open Matrix MeasureTheory Set
open scoped Matrix BigOperators ENNReal
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem originalSelectedSignedL1_851
    (Q : Matrix ι ι ℝ) (hQ : Q.PosDef) (β : ℂ) (hβ : 0 < β.re)
    (f : (ι → ℝ) → ℂ) (hf : Measurable f) :
    (∫⁻ z, ENNReal.ofReal ‖MagneticGrid.originalJoinedDensity944 Q β z * f z‖) =
      ENNReal.ofReal ((‖β‖ / β.re)^((Fintype.card ι:ℝ)/2)) *
      (∫⁻ z, ENNReal.ofReal ‖f z‖ ∂originalGaussianMeasure944 (β.re • Q)) := by
  let Qr := β.re • Q
  let Z := originalGaussianPartition944 Qr
  let c := (‖β‖ / β.re)^((Fintype.card ι:ℝ)/2)
  have hZ : 0 < Z := originalGaussianPartitionPositive944 Qr (originalPositiveCovarianceScale944 hQ hβ)
  have hc : 0 ≤ c := Real.rpow_nonneg (div_nonneg (norm_nonneg _) hβ.le) _
  have hd : Measurable (originalGaussianDensity944 Qr) := by
    unfold originalGaussianDensity944
    have h := originalRealQuadraticMeas944 Qr
    fun_prop
  have hm : Measurable (fun z => ENNReal.ofReal ‖f z‖) := by fun_prop
  have he (z : ι → ℝ) : ENNReal.ofReal ‖MagneticGrid.originalJoinedDensity944 Q β z * f z‖ =
      ENNReal.ofReal c * ((ENNReal.ofReal Z)⁻¹ * (originalGaussianDensity944 Qr z * ENNReal.ofReal ‖f z‖)) := by
    rw [norm_mul, MagneticGrid.originalJoinedDensity944, originalComplexDensityMagnitude944 Q hQ β hβ]
    change ENNReal.ofReal ((c * (Real.exp (-originalRealQuadratic944 Qr z/2)/Z)) * ‖f z‖) = _
    rw [ENNReal.ofReal_mul (mul_nonneg hc (div_nonneg (Real.exp_pos _).le hZ.le)),
      ENNReal.ofReal_mul hc, ENNReal.ofReal_div_of_pos hZ]
    unfold originalGaussianDensity944
    rw [div_eq_mul_inv]
    ac_rfl
  change (∫⁻ z, ENNReal.ofReal ‖MagneticGrid.originalJoinedDensity944 Q β z * f z‖) =
    ENNReal.ofReal c * (∫⁻ z, ENNReal.ofReal ‖f z‖ ∂originalGaussianMeasure944 Qr)
  simp_rw [he]
  rw [originalGaussianMeasure944, lintegral_smul_measure, lintegral_withDensity_eq_lintegral_mul _ hd hm]
  have hZn : ENNReal.ofReal Z ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hZ)
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr hZn)]
  rfl


variable {γ κ χ : Type} [Fintype γ] [Fintype κ] [Fintype χ]

/-- Signed absolute coefficient bound (12.9) on the one complete selected
marginal, including the genuine complex-density cover charge. -/
theorem originalSelectedSignedComponentBound851
    (Q C : Matrix ι ι ℝ) (hQ : Q.PosDef) (β : ℂ) (hβ : 0 < β.re)
    {K D a R B S : ℝ} (hK : 0 < K) (hC : (β.re • Q)*C=1)
    (hcap : (K • (1:Matrix ι ι ℝ)-C).PosSemidef)
    (ha : 0≤a) (has : 2*a≤1/(2*K)) (e : κ×χ↪ι)
    (d : γ→ι→ℝ) (x : γ→ℝ) (F : γ→(ι→ℝ)→ℝ)
    (hd : ∀ g i,0≤d g i) (hx : ∀ g,0≤x g)
    (hD : ∀ g,∑ i,d g i≤D)
    (hsmall : ∀ i,16*(∑ g,d g i*x g)≤1/(2*K))
    (hF : ∀ g z,0≤F g z) (hmF : ∀ g,Measurable (F g))
    (hFbound : ∀ g z,F g z≤x g*Real.exp (2*x g*(1+∑ i,d g i*(z i)^2)))
    (k : ℕ) (score bounded : (ι→ℝ)→ℝ) (hS : 0≤S) (hmS : Measurable score)
    (hscore : ∀ z,0≤score z ∧ score z≤S*(1+∑ i,(z i)^2)^k)
    (hB : 0≤B) (hbounded : ∀ z,0≤bounded z ∧ bounded z≤B)
    (f : (ι→ℝ)→ℂ) (hf : Measurable f)
    (henv : ∀ z, ENNReal.ofReal ‖f z‖ ≤
      ENNReal.ofReal (bounded z*(∏ g,F g z)*score z)*
      ({z:ι→ℝ|∀ j:κ,R^2≤∑ c:χ,(z (e (j,c)))^2}.indicator (fun _=>1) z)) :
    (∫⁻ z, ENNReal.ofReal ‖MagneticGrid.originalJoinedDensity944 Q β z * f z‖) ≤
      ENNReal.ofReal ((‖β‖/β.re)^((Fintype.card ι:ℝ)/2)) *
      (ENNReal.ofReal B*
        (ENNReal.ofReal ((∏ g,x g)^4*Real.exp ((8+16*K*D)*(∑ g,x g))))^(1/4:ℝ)*
        (ENNReal.ofReal (Real.exp ((2*a*K*(Fintype.card χ:ℝ)-a*R^2)*(Fintype.card κ:ℝ))))^(1/4:ℝ)*
        (ENNReal.ofReal (S^2*((2*k).factorial:ℝ)*
          (4*(1+K)*((Fintype.card ι:ℝ)+1))^(2*k)*Real.exp (3/4)))^(1/2:ℝ)) := by
  rw [originalSelectedSignedL1_851 Q hQ β hβ f hf]
  apply mul_le_mul_left'
  apply (lintegral_mono henv).trans
  exact originalSelectedGaussianComponent944 C (β.re • Q) hK
    (originalPositiveCovarianceScale944 hQ hβ) hC hcap ha has e d x F hd hx hD hsmall hF hmF
    hFbound k score bounded hS hmS hscore hB hbounded


/-- The actual `Integrable` requirement of joined complex factorization
follows from a finite bound on the one selected real marginal; no
independent complex absolute-integrability hypothesis remains. -/
theorem originalSelectedSignedIntegrable851
    (Q : Matrix ι ι ℝ) (hQ : Q.PosDef) (β : ℂ) (hβ : 0 < β.re)
    (f : (ι → ℝ) → ℂ) (hf : Measurable f)
    (H : ℝ≥0∞) (hH : H ≠ ⊤)
    (hbound : (∫⁻ z, ENNReal.ofReal ‖f z‖ ∂originalGaussianMeasure944 (β.re • Q)) ≤ H) :
    Integrable (fun z => MagneticGrid.originalJoinedDensity944 Q β z * f z) := by
  constructor
  · apply Measurable.aestronglyMeasurable
    unfold MagneticGrid.originalJoinedDensity944
    have h := originalRealQuadraticMeas944 Q
    fun_prop
  · rw [hasFiniteIntegral_iff_norm, originalSelectedSignedL1_851 Q hQ β hβ f hf]
    exact lt_of_le_of_lt (mul_le_mul_left' hbound _) (lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hH))

#print axioms originalSelectedSignedIntegrable851
#print axioms originalSelectedSignedComponentBound851
#print axioms originalSelectedSignedL1_851
end
end XuGap

/-! Original complete selected finite payload with actual full-incident
owner queries, genuine frozen-owner factors, selected optional ratio
labels, and actual distinct vector-tail event. The signed (12.9)
integral and complex Integrable follow from the literal product;
there is no independent henv or final signed L1 assumption. -/
noncomputable section
namespace XuGap.NativeSchwartz
open scoped BigOperators ENNReal Matrix
open Matrix MeasureTheory Finset Set XuGap
variable {X Seed Label L γ ι κ χ : Type} [PseudoMetricSpace X] [Fintype X]
  [Fintype Seed] [Fintype Label] [DecidableEq Label] [DecidableEq L]
  [Fintype γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype χ]
local instance (sites:Seed→Finset X)(r:ℝ):DecidableEq (originalFullSeedComponent851 sites r):=Classical.decEq _

theorem originalActualFullIncidentComponentIntegrated851
    (sites : Seed→Finset X) (r : ℝ) (hr : 0≤r) (kind : Label→OriginalShortMandatoryKind851)
    (anchors : Label→Finset X)
    (hdiam : ∀ l x,x∈anchors l→∀ y,y∈anchors l→dist x y≤8*r)
    (mandatory : Label→(ι→ℝ)→ℂ)
    (frozen : Finset L) (site : L→X) (frozenFactor : L→(ι→ℝ)→ℂ)
    (hfrozen : ∀ l∈frozen, ∃ s, site l∈originalFullSeedHalo851 sites r s)
    (ratio : γ→(ι→ℝ)→ℂ) (base score : (ι→ℝ)→ℂ)
    (ownerPrice : originalFullSeedComponent851 sites r→ℝ)
    (F : γ→(ι→ℝ)→ℝ) (P : (ι→ℝ)→ℝ) (B₀ : ℝ)
    (howner0 : ∀ c,0≤ownerPrice c) (hF0 : ∀ g z,0≤F g z)
    (hB₀ : 0≤B₀)
    (howner : ∀ c z, ‖(∏ l ∈ originalFullMandatoryQueries851 sites r kind anchors c, mandatory l z) *
      (∏ l ∈ originalFullFrozenFor851 sites r frozen site c, frozenFactor l z)‖≤ownerPrice c)
    (hratio : ∀ g z,‖ratio g z‖≤F g z) (hbase : ∀ z,‖base z‖≤B₀)
    (hscore : ∀ z,‖score z‖≤P z)
    (e : κ×χ↪ι) (R : ℝ)
    (hrare : ∀ z, ¬ (∀ j:κ,R^2≤∑ c:χ,(z (e (j,c)))^2) → base z=0)
    (Q C : Matrix ι ι ℝ) (hQ : Q.PosDef) (β : ℂ) (hβ : 0<β.re)
    {K D a S : ℝ} (hK : 0<K) (hC : (β.re • Q)*C=1)
    (hcap : (K • (1:Matrix ι ι ℝ)-C).PosSemidef)
    (ha : 0≤a) (has : 2*a≤1/(2*K))
    (d : γ→ι→ℝ) (x : γ→ℝ)
    (hd : ∀ g i,0≤d g i) (hx : ∀ g,0≤x g)
    (hD : ∀ g,∑ i,d g i≤D)
    (hsmall : ∀ i,16*(∑ g,d g i*x g)≤1/(2*K))
    (hmF : ∀ g,Measurable (F g))
    (hFbound : ∀ g z,F g z≤x g*Real.exp (2*x g*(1+∑ i,d g i*(z i)^2)))
    (k : ℕ) (hS : 0≤S) (hmP : Measurable P)
    (hP : ∀ z,0≤P z ∧ P z≤S*(1+∑ i,(z i)^2)^k)
    (hf : Measurable (originalFullSelectedActualPayload851 sites r kind anchors mandatory frozen frozenFactor ratio base score)) :
    let f:=originalFullSelectedActualPayload851 sites r kind anchors mandatory frozen frozenFactor ratio base score
    let B:=(∏ c∈Finset.univ.image (originalFullSeedOwner851 sites r),ownerPrice c)*B₀
    let price:=ENNReal.ofReal B*
        (ENNReal.ofReal ((∏ g,x g)^4*Real.exp ((8+16*K*D)*(∑ g,x g))))^(1/4:ℝ)*
        (ENNReal.ofReal (Real.exp ((2*a*K*(Fintype.card χ:ℝ)-a*R^2)*(Fintype.card κ:ℝ))))^(1/4:ℝ)*
        (ENNReal.ofReal (S^2*((2*k).factorial:ℝ)*
          (4*(1+K)*((Fintype.card ι:ℝ)+1))^(2*k)*Real.exp (3/4)))^(1/2:ℝ)
    (∫⁻ z, ENNReal.ofReal ‖MagneticGrid.originalJoinedDensity944 Q β z * f z‖) ≤
      ENNReal.ofReal ((‖β‖/β.re)^((Fintype.card ι:ℝ)/2))*price ∧
    Integrable (fun z=>MagneticGrid.originalJoinedDensity944 Q β z * f z) := by
  classical
  intro f B price
  have hB : 0≤B := mul_nonneg (Finset.prod_nonneg fun c _=>howner0 c) hB₀
  have he := originalFullSelectedActualPayloadEnvelope851 sites r hr kind anchors hdiam mandatory
    frozen site frozenFactor hfrozen ratio base score ownerPrice F P B₀ howner0 hF0
    (fun z=>(hP z).1) hB₀ howner hratio hbase hscore e R hrare
  have henv : ∀ z, ENNReal.ofReal ‖f z‖≤
      ENNReal.ofReal (B*(∏ g,F g z)*P z)*
      ({z:ι→ℝ|∀ j:κ,R^2≤∑ c:χ,(z (e (j,c)))^2}.indicator (fun _=>1) z) := he
  have hReal : (∫⁻ z, ENNReal.ofReal ‖f z‖ ∂originalGaussianMeasure944 (β.re • Q)) ≤ price := by
    apply (lintegral_mono henv).trans
    exact originalSelectedGaussianComponent944 C (β.re • Q) hK
      (originalPositiveCovarianceScale944 hQ hβ) hC hcap ha has e d x F hd hx hD hsmall hF0 hmF
      hFbound k P (fun _=>B) hS hmP hP hB (fun _=>⟨hB,le_rfl⟩)
  have hfinite : price ≠ ⊤ := by
    unfold price
    apply ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_) ?_) ?_
    all_goals exact ENNReal.rpow_ne_top_of_nonneg (by positivity) ENNReal.ofReal_ne_top
  constructor
  · rw [originalSelectedSignedL1_851 Q hQ β hβ f hf]
    exact mul_le_mul_left' hReal _
  · exact originalSelectedSignedIntegrable851 Q hQ β hβ f hf price hfinite hReal

#print axioms originalActualFullIncidentComponentIntegrated851
end XuGap.NativeSchwartz
end


namespace XuGap.NativeSchwartz
noncomputable section
open scoped BigOperators ENNReal Matrix
open Matrix MeasureTheory Finset Set XuGap
variable {X Seed Label L γ ι κ χ SL SK : Type} [PseudoMetricSpace X] [Fintype X]
  [Fintype Seed] [Fintype Label] [DecidableEq Label] [DecidableEq L]
  [Fintype γ] [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype χ]
  [Fintype SL] [DecidableEq SL] [LT SK] {Path : SL → Type*} [∀ s,Fintype (Path s)]
local instance (sites:Seed→Finset X)(r:ℝ):DecidableEq (originalFullSeedComponent851 sites r):=Classical.decEq _

/-- The actual selected integrated payload receives its base envelope
from the finite actual path-resolved valid matching sum. Complete true
per-path weights and signed numerical payload equality must be supplied
before clipping; no independent hbase or final integral assumption. -/
theorem originalActualFullIncidentMatchingIntegrated851
    (sites : Seed→Finset X) (r : ℝ) (hr : 0≤r) (kind : Label→OriginalShortMandatoryKind851)
    (anchors : Label→Finset X)
    (hdiam : ∀ l x,x∈anchors l→∀ y,y∈anchors l→dist x y≤8*r)
    (mandatory : Label→(ι→ℝ)→ℂ)
    (frozen : Finset L) (site : L→X) (frozenFactor : L→(ι→ℝ)→ℂ)
    (hfrozen : ∀ l∈frozen, ∃ s, site l∈originalFullSeedHalo851 sites r s)
    (ratio : γ→(ι→ℝ)→ℂ) (base score : (ι→ℝ)→ℂ)
    (ownerPrice : originalFullSeedComponent851 sites r→ℝ)
    (F : γ→(ι→ℝ)→ℝ) (P : (ι→ℝ)→ℝ) (B₀ : ℝ)
    (howner0 : ∀ c,0≤ownerPrice c) (hF0 : ∀ g z,0≤F g z)
    (hB₀ : 0≤B₀)
    (howner : ∀ c z, ‖(∏ l ∈ originalFullMandatoryQueries851 sites r kind anchors c, mandatory l z) *
      (∏ l ∈ originalFullFrozenFor851 sites r frozen site c, frozenFactor l z)‖≤ownerPrice c)
    (hratio : ∀ g z,‖ratio g z‖≤F g z)
    (key : SL ↪ SK)
    (dec : ∀ s, Path s → XuGap.MagneticGrid.ActualChoice851 SK)
    (w : (ι→ℝ) → (∀ s, Path s → ℝ))
    (u rmatch scalarCap : ℝ) (hu : 0<u)
    (hscalar0 : 0≤scalarCap)
    (hw : ∀ z s t,0≤w z s t)
    (hrow : ∀ z s,∑ t,w z s t*XuGap.MagneticGrid.actualPathAux851 u (dec s t)≤rmatch)
    (scalarFactor : (ι→ℝ)→ℂ)
    (piece : (ι→ℝ)→((∀ s,Path s)→ℂ))
    (hscalar : ∀ z,‖scalarFactor z‖≤scalarCap)
    (hpiece : ∀ z t,‖piece z t‖≤XuGap.MagneticGrid.actualValidPathBareWeight851
      key dec (w z) t)
    (hbaseExact : ∀ z, base z = scalarFactor z * (∑ t,piece z t))
    (hprice : scalarCap*rmatch^(Fintype.card SL)≤B₀)
    (hscore : ∀ z,‖score z‖≤P z)
    (e : κ×χ↪ι) (R : ℝ)
    (hrare : ∀ z, ¬ (∀ j:κ,R^2≤∑ c:χ,(z (e (j,c)))^2) → base z=0)
    (Q C : Matrix ι ι ℝ) (hQ : Q.PosDef) (β : ℂ) (hβ : 0<β.re)
    {K D a S : ℝ} (hK : 0<K) (hC : (β.re • Q)*C=1)
    (hcap : (K • (1:Matrix ι ι ℝ)-C).PosSemidef)
    (ha : 0≤a) (has : 2*a≤1/(2*K))
    (d : γ→ι→ℝ) (x : γ→ℝ)
    (hd : ∀ g i,0≤d g i) (hx : ∀ g,0≤x g)
    (hD : ∀ g,∑ i,d g i≤D)
    (hsmall : ∀ i,16*(∑ g,d g i*x g)≤1/(2*K))
    (hmF : ∀ g,Measurable (F g))
    (hFbound : ∀ g z,F g z≤x g*Real.exp (2*x g*(1+∑ i,d g i*(z i)^2)))
    (k : ℕ) (hS : 0≤S) (hmP : Measurable P)
    (hP : ∀ z,0≤P z ∧ P z≤S*(1+∑ i,(z i)^2)^k)
    (hf : Measurable (originalFullSelectedActualPayload851 sites r kind anchors mandatory frozen frozenFactor ratio base score)) :
    let f:=originalFullSelectedActualPayload851 sites r kind anchors mandatory frozen frozenFactor ratio base score
    let B:=(∏ c∈Finset.univ.image (originalFullSeedOwner851 sites r),ownerPrice c)*B₀
    let price:=ENNReal.ofReal B*
        (ENNReal.ofReal ((∏ g,x g)^4*Real.exp ((8+16*K*D)*(∑ g,x g))))^(1/4:ℝ)*
        (ENNReal.ofReal (Real.exp ((2*a*K*(Fintype.card χ:ℝ)-a*R^2)*(Fintype.card κ:ℝ))))^(1/4:ℝ)*
        (ENNReal.ofReal (S^2*((2*k).factorial:ℝ)*
          (4*(1+K)*((Fintype.card ι:ℝ)+1))^(2*k)*Real.exp (3/4)))^(1/2:ℝ)
    (∫⁻ z, ENNReal.ofReal ‖MagneticGrid.originalJoinedDensity944 Q β z * f z‖) ≤
      ENNReal.ofReal ((‖β‖/β.re)^((Fintype.card ι:ℝ)/2))*price ∧
    Integrable (fun z=>MagneticGrid.originalJoinedDensity944 Q β z * f z) := by
  classical
  have hbase : ∀ z,‖base z‖≤B₀ := by
    intro z
    rw [hbaseExact z, norm_mul]
    have hsum : ‖∑ t,piece z t‖≤rmatch^(Fintype.card SL) :=
      XuGap.MagneticGrid.actualFullPathSignedPayloadBound851 key dec (w z) u rmatch hu
        (hw z) (hrow z) (piece z) (hpiece z)
    exact (mul_le_mul (hscalar z) hsum (norm_nonneg _) hscalar0).trans hprice
  exact originalActualFullIncidentComponentIntegrated851 sites r hr kind anchors hdiam mandatory
    frozen site frozenFactor hfrozen ratio base score ownerPrice F P B₀ howner0 hF0 hB₀
    howner hratio hbase hscore e R hrare Q C hQ β hβ hK hC hcap ha has d x hd hx hD hsmall
    hmF hFbound k hS hmP hP hf

#print axioms originalActualFullIncidentMatchingIntegrated851
end
end XuGap.NativeSchwartz
