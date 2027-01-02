import ActualOldRatioOriginalPhysicalChainLabels432

/-! Actual geometric finite ratio keep saturation, using the original
linear and arbitrary-list RatioLabel and the original physical
color-variant decoder. A finite selected set is replaced by the
complete fibers only at the ORIGINAL geometric truncation, never
declared equivalent to an arbitrary earlier subset. Explicit endpoint
read closure uses the same active link injection. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap.ActualFiniteSU2OverlapU01
variable {N : ℕ+} {I : Type} [Fintype I] [DecidableEq I]
local instance : NeZero N.val := ⟨N.ne_zero⟩
local notation "Col" => Link N.val × Fin 3
variable (loc : I ↪ Col)
variable (hColor : ∀i:I,∀c:Fin 3,∃j:I,loc j=((loc i).1,c))
local instance : DecidableEq (RatioLabel Col I) := Classical.decEq _

/-- Complete actual numbered color fiber of the original physical
ordered path key, including arbitrary repeated intermediate node
positions of the quadratic label. -/
def actualRatioColorFiberSetJan02 (a : RatioLabel Col I) :
    Finset (RatioLabel Col I) :=
  match a with
  | .linear i =>
      (Finset.univ : Finset (Fin 3)).image (actualOldRatioLinearColorVariant432 loc hColor i)
  | .quadratic i j x l =>
      (Finset.univ : Finset (ActualOldRatioFullColorResolution432 l)).image
        (actualOldRatioQuadraticColorVariant432 loc hColor i j x l)

theorem actualRatioColorFiberSetMemJan02 (a b : RatioLabel Col I) :
    b ∈ actualRatioColorFiberSetJan02 loc hColor a ↔
      actualOldRatioPhysicalChainKey432 loc b =
        actualOldRatioPhysicalChainKey432 loc a := by
  classical
  cases a with
  | linear i =>
      constructor
      · intro hb
        obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
        exact actualOldRatioLinearColorVariantKey432 loc hColor i c
      · intro hb
        cases b with
        | linear j =>
            have hj : (loc j).1 = (loc i).1 := by
              simpa [actualOldRatioPhysicalChainKey432] using hb
            apply Finset.mem_image.mpr
            refine ⟨(loc j).2,Finset.mem_univ _,?_⟩
            change RatioLabel.linear (actualOldRatioEndpointColor432 loc hColor i (loc j).2) = RatioLabel.linear j
            apply congrArg RatioLabel.linear
            apply loc.injective
            rw [actualOldRatioEndpointColorLoc432]
            exact Prod.ext hj.symm rfl
        | quadratic j k x l =>
            simp [actualOldRatioPhysicalChainKey432] at hb
  | quadratic i j x l =>
      constructor
      · intro hb
        obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp hb
        exact actualOldRatioQuadraticColorVariantKey432 loc hColor i j x l c
      · intro hb
        obtain ⟨c,hc⟩ := actualOldRatioQuadraticColorVariantSurjectivity432
          loc hColor i j x l b hb
        exact Finset.mem_image.mpr ⟨c,Finset.mem_univ _,hc⟩

/-- A geometric finite selected base cut is expanded to ALL literal
original color labels. Duplicated representatives of one physical key
give a set union, not a new multiplicity. -/
def actualRatioPhysicalColorSaturationJan02 (S : Finset (RatioLabel Col I)) :
    Finset (RatioLabel Col I) :=
  S.biUnion (actualRatioColorFiberSetJan02 loc hColor)

theorem actualRatioPhysicalColorSaturationMemJan02
    (S : Finset (RatioLabel Col I)) (b : RatioLabel Col I) :
    b ∈ actualRatioPhysicalColorSaturationJan02 loc hColor S ↔
      ∃ a ∈ S, actualOldRatioPhysicalChainKey432 loc b =
        actualOldRatioPhysicalChainKey432 loc a := by
  simp [actualRatioPhysicalColorSaturationJan02,Finset.mem_biUnion,
    actualRatioColorFiberSetMemJan02]

theorem actualRatioPhysicalColorSaturationIdemJan02
    (S : Finset (RatioLabel Col I)) :
    actualRatioPhysicalColorSaturationJan02 loc hColor
      (actualRatioPhysicalColorSaturationJan02 loc hColor S) =
        actualRatioPhysicalColorSaturationJan02 loc hColor S := by
  ext b
  simp only [actualRatioPhysicalColorSaturationMemJan02]
  constructor
  · rintro ⟨a,⟨c,hc,hac⟩,hba⟩
    exact ⟨c,hc,hba.trans hac⟩
  · rintro ⟨a,ha,hba⟩
    exact ⟨a,⟨a,ha,rfl⟩,hba⟩

/-- Real finite label injection of the saturated geometric cut. -/
def actualRatioSaturatedLabelEmbeddingJan02 (S : Finset (RatioLabel Col I)) :
    ↥(actualRatioPhysicalColorSaturationJan02 loc hColor S) ↪ RatioLabel Col I :=
  ⟨Subtype.val,Subtype.val_injective⟩

/-- Original endpoint Z bank is closed under the three actual active
colors at its physical links. This changes explicit Gaussian
coordinate support, not the raw U argument or physical link set. -/
def actualRatioEndpointColorClosureJan02 (U : Finset I) : Finset I := by
  classical
  exact Finset.univ.filter (fun i => ∃j∈U,(loc i).1=(loc j).1)

theorem actualRatioEndpointClosureMemJan02 (U : Finset I) (i : I) :
    i ∈ actualRatioEndpointColorClosureJan02 loc U ↔
      ∃j∈U,(loc i).1=(loc j).1 := by
  classical
  simp [actualRatioEndpointColorClosureJan02]

theorem actualRatioEndpointClosureContainsJan02 (U : Finset I) (i : I)
    (hi:i∈U) (c:Fin 3) :
    actualOldRatioEndpointColor432 loc hColor i c ∈
      actualRatioEndpointColorClosureJan02 loc U := by
  apply (actualRatioEndpointClosureMemJan02 loc U _).mpr
  exact ⟨i,hi,by simp [actualOldRatioEndpointColorLoc432]⟩

theorem actualRatioEndpointClosurePhysicalJan02 (U : Finset I) :
    (actualRatioEndpointColorClosureJan02 loc U).image (fun i=>(loc i).1) =
      U.image (fun i=>(loc i).1) := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨i,hi,hix⟩:=Finset.mem_image.mp hx
    obtain ⟨j,hj,hij⟩:=(actualRatioEndpointClosureMemJan02 loc U i).mp hi
    exact Finset.mem_image.mpr ⟨j,hj,hij.symm.trans hix⟩
  · intro hx
    obtain ⟨i,hi,hix⟩:=Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨i,(actualRatioEndpointClosureMemJan02 loc U i).mpr
      ⟨i,hi,rfl⟩,hix⟩

theorem actualRatioPhysicalEndpointListsJan02 (a b : RatioLabel Col I)
    (h : actualOldRatioPhysicalChainKey432 loc a =
      actualOldRatioPhysicalChainKey432 loc b) :
    (ratioEndpoints a).map (fun i => (loc i).1) =
      (ratioEndpoints b).map (fun i => (loc i).1) := by
  cases a <;> cases b <;>
    simp_all [ratioEndpoints,actualOldRatioPhysicalChainKey432]

def actualRatioSelectedEndpointSetJan02 (S : Finset (RatioLabel Col I)) : Finset I :=
  S.biUnion (fun a => (ratioEndpoints a).toFinset)

theorem actualRatioSaturatedEndpointSetJan02 (S : Finset (RatioLabel Col I)) :
    actualRatioSelectedEndpointSetJan02 (actualRatioPhysicalColorSaturationJan02 loc hColor S) =
      actualRatioEndpointColorClosureJan02 loc (actualRatioSelectedEndpointSetJan02 S) := by
  classical
  ext i
  constructor
  · intro hi
    obtain ⟨b,hb,hib⟩ := Finset.mem_biUnion.mp hi
    obtain ⟨a,ha,hkey⟩ :=
      (actualRatioPhysicalColorSaturationMemJan02 loc hColor S b).mp hb
    have hphys : (loc i).1 ∈ (ratioEndpoints a).map (fun j => (loc j).1) := by
      rw [←actualRatioPhysicalEndpointListsJan02 loc b a hkey]
      exact List.mem_map.mpr ⟨i,List.mem_toFinset.mp hib,rfl⟩
    obtain ⟨j,hj,hji⟩ := List.mem_map.mp hphys
    exact (actualRatioEndpointClosureMemJan02 loc _ i).mpr
      ⟨j,Finset.mem_biUnion.mpr ⟨a,ha,List.mem_toFinset.mpr hj⟩,hji.symm⟩
  · intro hi
    obtain ⟨j,hj,hij⟩ := (actualRatioEndpointClosureMemJan02 loc _ i).mp hi
    obtain ⟨a,ha,hja⟩ := Finset.mem_biUnion.mp hj
    have he : actualOldRatioEndpointColor432 loc hColor j (loc i).2 = i := by
      apply loc.injective
      rw [actualOldRatioEndpointColorLoc432]
      exact Prod.ext hij.symm rfl
    cases a with
    | linear k =>
        have hjk:j=k:=by simpa [ratioEndpoints] using hja
        subst k
        let b := actualOldRatioLinearColorVariant432 loc hColor j (loc i).2
        refine Finset.mem_biUnion.mpr ⟨b,?_,?_⟩
        · apply (actualRatioPhysicalColorSaturationMemJan02 loc hColor S b).mpr
          exact ⟨RatioLabel.linear j,ha,
            actualOldRatioLinearColorVariantKey432 loc hColor j (loc i).2⟩
        · simp [b,actualOldRatioLinearColorVariant432,ratioEndpoints,he]
    | quadratic a b x l =>
        have hjab:j=a∨j=b:=by simpa [ratioEndpoints] using hja
        rcases hjab with hja|hjb
        · subst a
          let c : ActualOldRatioFullColorResolution432 l :=
            ((loc i).2,0,0,fun _=>0)
          let q := actualOldRatioQuadraticColorVariant432 loc hColor j b x l c
          refine Finset.mem_biUnion.mpr ⟨q,?_,?_⟩
          · apply (actualRatioPhysicalColorSaturationMemJan02 loc hColor S q).mpr
            exact ⟨RatioLabel.quadratic j b x l,ha,
              actualOldRatioQuadraticColorVariantKey432 loc hColor j b x l c⟩
          · simp [q,c,actualOldRatioQuadraticColorVariant432,ratioEndpoints,he]
        · subst b
          let c : ActualOldRatioFullColorResolution432 l :=
            (0,(loc i).2,0,fun _=>0)
          let q := actualOldRatioQuadraticColorVariant432 loc hColor a j x l c
          refine Finset.mem_biUnion.mpr ⟨q,?_,?_⟩
          · apply (actualRatioPhysicalColorSaturationMemJan02 loc hColor S q).mpr
            exact ⟨RatioLabel.quadratic a j x l,ha,
              actualOldRatioQuadraticColorVariantKey432 loc hColor a j x l c⟩
          · simp [q,c,actualOldRatioQuadraticColorVariant432,ratioEndpoints,he]

end Step17Source.Occupied.Marked
