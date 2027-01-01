import ActualChronologicalHeldPathSource432
import ActualOldPositiveExteriorBasisEnvelope432

/-! Actual selected local post-Wick graph/scalar occurrence
basis-price bank. Coefficients use the genuine same common
path labels, h² on graph letters, no h on closed scalar.
The divisor is NOT included, and no unrestricted graph exp.
This gives the graph basis price consumed by B1 p_next. -/
namespace Step17Source.Occupied.Marked
open Step17Source.Occupied.HardTwo
open OriginalActualCompletePathMatrix948
open XuGap.ActualGeneratedSeedGeometry851 XuGap.ActualExteriorCoefficientRead851
open XuGap.ActualWickOrderedRecords851
open scoped Matrix BigOperators
noncomputable section
variable {G Chart:Type}[Fintype G][LinearOrder G][DecidableEq G]
variable [LinearOrder (EndLabel G)]
variable (D SLog:ActualHeldPathFamily Chart G G)

abbrev ActualOldSelectedPostRole432:Type:=
  Option (ActualPostGraphKey D.shape⊕ActualClosedScalarKey SLog.shape)

/-- Exactly the three possible post-Wick roles in the original
selected numbered component: graph, closed scalar, or identity
(other actual role already paid in the raw/old/comparison). -/
def actualOldSelectedPostRoleValue432
    (h:ℝ)(z:Chart)(k:ActualOldSelectedPostRole432 D SLog):GraphExt G:=
  match k with
  | none=>1
  | some (.inl r)=>actualPostGraphWeightedOccurrence (D.at z) h r
  | some (.inr r)=>actualClosedScalarOccurrence (SLog.at z) r

def actualOldSelectedPostRolePrice432
    (h:ℝ)(dPrice:ActualPostGraphKey D.shape→ℝ)
    (sPrice:ActualClosedScalarKey SLog.shape→ℝ)
    (k:ActualOldSelectedPostRole432 D SLog)(B:Finset (EndLabel G)):ℝ:=
  match k with
  | none=>‖actualOutputCoefficient B (1:GraphExt G)‖
  | some (.inl r)=>h^2*dPrice r*
      ‖actualOutputCoefficient B
        (openProduct (signedBasis (EndLabel G)) [.inl r.1,.inr r.2.1])‖
  | some (.inr r)=>sPrice r*‖actualOutputCoefficient B (1:GraphExt G)‖

theorem actualOldSelectedPostRolePrice_bound432
    (h:ℝ)(dPrice:ActualPostGraphKey D.shape→ℝ)
    (sPrice:ActualClosedScalarKey SLog.shape→ℝ)
    (hd:∀z r,‖(D.at z).coef r.1 r.2.1 r.2.2‖≤dPrice r)
    (hs:∀z r,‖(SLog.at z).coef r.1 r.1 r.2‖≤sPrice r)
    (z:Chart)(k:ActualOldSelectedPostRole432 D SLog)(B:Finset (EndLabel G)):
    ‖actualOutputCoefficient B (actualOldSelectedPostRoleValue432 D SLog h z k)‖≤
      actualOldSelectedPostRolePrice432 D SLog h dPrice sPrice k B:=by
  rcases k with _| (r|r)
  · rfl
  · simp only [actualOldSelectedPostRoleValue432,actualOldSelectedPostRolePrice432,
      actualPostGraphWeightedOccurrence,map_smul,smul_eq_mul,norm_mul,norm_pow,
      Complex.norm_real,Real.norm_eq_abs,sq_abs]
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hd z r) (sq_nonneg h)) (norm_nonneg _)
  · simp only [actualOldSelectedPostRoleValue432,actualOldSelectedPostRolePrice432,
      actualClosedScalarOccurrence,Algebra.algebraMap_eq_smul_one,map_smul,smul_eq_mul,norm_mul]
    exact mul_le_mul_of_nonneg_right (hs z r) (norm_nonneg _)

/-- The selected order is the original component's numbered
exponent order. Collisions and graph exterior anticommutation
are handled by the actual positive basis multiplication kernel. -/
def actualOldSelectedPostBasisPrice432
    (h:ℝ)(dp:ActualPostGraphKey D.shape→ℝ)(sp:ActualClosedScalarKey SLog.shape→ℝ):
    List (ActualOldSelectedPostRole432 D SLog)→Finset (EndLabel G)→ℝ
  | []=>fun B=>‖actualOutputCoefficient B (1:GraphExt G)‖
  | k::ks=>actualOldPositiveExteriorBasisProduct432
      (actualOldSelectedPostRolePrice432 D SLog h dp sp k)
      (actualOldSelectedPostBasisPrice432 h dp sp ks)

theorem actualOldSelectedPostBasisPrice_bound432
    (h:ℝ)(dp:ActualPostGraphKey D.shape→ℝ)(sp:ActualClosedScalarKey SLog.shape→ℝ)
    (hd:∀z r,‖(D.at z).coef r.1 r.2.1 r.2.2‖≤dp r)
    (hs:∀z r,‖(SLog.at z).coef r.1 r.1 r.2‖≤sp r)
    (z:Chart)(keys:List (ActualOldSelectedPostRole432 D SLog))
    (B:Finset (EndLabel G)):
    ‖actualOutputCoefficient B
      ((keys.map (actualOldSelectedPostRoleValue432 D SLog h z)).prod)‖≤
      actualOldSelectedPostBasisPrice432 D SLog h dp sp keys B:=by
  induction keys generalizing B with
  | nil=>simp [actualOldSelectedPostBasisPrice432]
  | cons k ks ih=>
    simp only [List.map_cons,List.prod_cons,actualOldSelectedPostBasisPrice432]
    exact actualOldPositiveExteriorBasisProduct_bound432 _ _ _ _
      (actualOldSelectedPostRolePrice_bound432 D SLog h dp sp hd hs z k) ih B

def actualOldSelectedPostRoleTotalPrice432
    (h:ℝ)(dp:ActualPostGraphKey D.shape→ℝ)(sp:ActualClosedScalarKey SLog.shape→ℝ)
    (k:ActualOldSelectedPostRole432 D SLog):ℝ:=
  match k with
  | none=>1
  | some (.inl r)=>h^2*dp r
  | some (.inr r)=>sp r

theorem actualOldSelectedPostRolePrice_mass432
    (h:ℝ)(dp:ActualPostGraphKey D.shape→ℝ)(sp:ActualClosedScalarKey SLog.shape→ℝ)
    (hd:∀r,0≤dp r)(hs:∀r,0≤sp r)(k:ActualOldSelectedPostRole432 D SLog):
    (∑B:Finset (EndLabel G),actualOldSelectedPostRolePrice432 D SLog h dp sp k B)≤
      actualOldSelectedPostRoleTotalPrice432 D SLog h dp sp k:=by
  rcases k with _| (r|r)
  · simp only [actualOldSelectedPostRolePrice432,actualOldSelectedPostRoleTotalPrice432]
    exact le_of_eq (actualPostWickL1_one (G:=G))
  · simp only [actualOldSelectedPostRolePrice432,actualOldSelectedPostRoleTotalPrice432,
      ←Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left
      (XuGap.ActualWickGeneratedBase851.actualCanonicalAllTargets _)
      (mul_nonneg (sq_nonneg h) (hd r))).trans_eq (mul_one _)
  · simp only [actualOldSelectedPostRolePrice432,actualOldSelectedPostRoleTotalPrice432,
      ←Finset.mul_sum]
    rw [show (∑ B:Finset (EndLabel G),‖actualOutputCoefficient B (1:GraphExt G)‖)=1
      from actualPostWickL1_one (G:=G),mul_one]

theorem actualOldSelectedPostBasisPrice_mass432
    (h:ℝ)(dp:ActualPostGraphKey D.shape→ℝ)(sp:ActualClosedScalarKey SLog.shape→ℝ)
    (hd:∀z r,‖(D.at z).coef r.1 r.2.1 r.2.2‖≤dp r)
    (hs:∀z r,‖(SLog.at z).coef r.1 r.1 r.2‖≤sp r)
    (z0:Chart)(keys:List (ActualOldSelectedPostRole432 D SLog)):
    (∑B:Finset (EndLabel G),actualOldSelectedPostBasisPrice432 D SLog h dp sp keys B)≤
      (keys.map (actualOldSelectedPostRoleTotalPrice432 D SLog h dp sp)).prod:=by
  induction keys with
  | nil=>
    simp only [actualOldSelectedPostBasisPrice432,List.map_nil,List.prod_nil]
    exact le_of_eq (actualPostWickL1_one (G:=G))
  | cons k ks ih=>
    simp only [actualOldSelectedPostBasisPrice432,List.map_cons,List.prod_cons]
    have hk:∀B,0≤actualOldSelectedPostRolePrice432 D SLog h dp sp k B:=
      fun B=>(norm_nonneg _).trans (actualOldSelectedPostRolePrice_bound432 D SLog
        h dp sp hd hs z0 k B)
    have hks:∀B,0≤actualOldSelectedPostBasisPrice432 D SLog h dp sp ks B:=
      fun B=>(norm_nonneg _).trans (actualOldSelectedPostBasisPrice_bound432 D SLog
        h dp sp hd hs z0 ks B)
    have hkm:=actualOldSelectedPostRolePrice_mass432 D SLog h dp sp
      (fun r=>(norm_nonneg _).trans (hd z0 r)) (fun r=>(norm_nonneg _).trans (hs z0 r)) k
    exact (actualOldPositiveExteriorBasisProduct_mass432 _ _ hk hks).trans
      (mul_le_mul hkm ih (Finset.sum_nonneg fun _ _=>hks _) 
        ((Finset.sum_nonneg fun _ _=>hk _).trans hkm))


section Component
open Paper.ActualAuthorGeneratedExteriorRead432
variable {N M:ℕ+}
variable {Old Seed K Optional:Type*}[Fintype Old][DecidableEq Old]
  [DecidableEq Seed][DecidableEq K][DecidableEq Optional]
local instance : Fintype (ActualPostGraphKey D.shape):=by
  letI:∀p q:G,Fintype (D.shape.Path p q):=D.shape.finite
  infer_instance
local instance : Fintype (ActualClosedScalarKey SLog.shape):=by
  letI:∀p:G,Fintype (SLog.shape.Path p p):=fun p=>SLog.shape.finite p p
  infer_instance
local instance : DecidableEq (ActualPostGraphKey D.shape):=Classical.decEq _
local instance : DecidableEq (ActualClosedScalarKey SLog.shape):=Classical.decEq _
variable (mult:ActualStageExponentKey D.shape SLog.shape Old→ℕ)
variable (L:ℕ)(cutN:Paper.Lattice N)
variable (Bset:Finset Seed)(Kset:Finset K)(O:Finset Optional)
local notation "Bank" => actualOccupiedSelectedBank mult Bset Kset O
local notation "Key" => ActualSelectedGasKey Bank

def actualOldSelectedPostRoleOfKey432 (i:Key):ActualOldSelectedPostRole432 D SLog:=
  match i.1 with
  | .inr (.inr (.inr ⟨.inr (.inl r),_⟩))=>some (.inl r)
  | .inr (.inr (.inr ⟨.inr (.inr r),_⟩))=>some (.inr r)
  | _=>none

theorem actualOldSelectedPostRoleOfKey_value432
    (h:ℝ)(z:Chart)(i:Key):
    actualOldSelectedPostRoleValue432 D SLog h z
      (actualOldSelectedPostRoleOfKey432 D SLog mult Bset Kset O i)=
      actualSelectedPostWickOccurrence (D.at z) (SLog.at z) mult Bset Kset O h i:=by
  unfold actualOldSelectedPostRoleOfKey432 actualSelectedPostWickOccurrence
  split <;> rfl

variable (read:Key→ActualOutputDecoratedRead N M)
variable (c:ActualPhysicalComponent N M L cutN Bank read)

def actualOldSelectedComponentPostRoles432:
    List (ActualOldSelectedPostRole432 D SLog):=
  List.ofFn fun i:ActualOldComponentPosition N M L cutN mult Bset Kset O read c=>
    actualOldSelectedPostRoleOfKey432 D SLog mult Bset Kset O
      (actualOldComponentKey N M L cutN mult Bset Kset O read c i)

def actualOldSelectedComponentPostBasisPrice432
    (h:ℝ)(dp:ActualPostGraphKey D.shape→ℝ)(sp:ActualClosedScalarKey SLog.shape→ℝ):
    Finset (EndLabel G)→ℝ:=
  actualOldSelectedPostBasisPrice432 D SLog h dp sp
    (actualOldSelectedComponentPostRoles432 D SLog mult L cutN Bset Kset O read c)

theorem actualOldSelectedComponentPostBasisPrice_bound432
    (h:ℝ)(dp:ActualPostGraphKey D.shape→ℝ)(sp:ActualClosedScalarKey SLog.shape→ℝ)
    (hd:∀z r,‖(D.at z).coef r.1 r.2.1 r.2.2‖≤dp r)
    (hs:∀z r,‖(SLog.at z).coef r.1 r.1 r.2‖≤sp r)
    (z:Chart)(B:Finset (EndLabel G)):
    ‖actualOutputCoefficient B
      (actualLocalPostWickProduct (D.at z) (SLog.at z) mult N M L cutN Bset Kset O read c h)‖≤
      actualOldSelectedComponentPostBasisPrice432 D SLog mult L cutN Bset Kset O read c
        h dp sp B:=by
  unfold actualOldSelectedComponentPostBasisPrice432
  have hb:=actualOldSelectedPostBasisPrice_bound432 D SLog h dp sp hd hs z
    (actualOldSelectedComponentPostRoles432 D SLog mult L cutN Bset Kset O read c) B
  simpa only [actualOldSelectedComponentPostRoles432,List.map_ofFn,
    actualOldSelectedPostRoleOfKey_value432,actualLocalPostWickProduct] using hb

end Component

end
end Step17Source.Occupied.Marked
