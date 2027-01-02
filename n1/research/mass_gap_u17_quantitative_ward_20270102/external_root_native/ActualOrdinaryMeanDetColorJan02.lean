import B7ActualOldAnalyticPairedRawEnergy432
import ActualFirstWindowDeterminantNumericalRole432

/-! Actual color-free labels of the mean short and determinant-tail
roles of the original gauge-only optional ticket source. The physical
mean selection and H200 anchor are native physical predicates. The
determinant root color is repeated at closure, not independently
summed again. This is source-only; full actual population/prices
and native replay are separate. -/
noncomputable section
namespace Step17Source.Occupied.Marked
open XuGap XuGap.ActualSixPhysicalRows851 XuGap.ActualEnergyOccurrence851
  XuGap.ActualPhysicalRowPriceBinding851 XuGap.ActualOwnerNativeAnchorAffineBind851
open scoped BigOperators

section Mean
variable {F B H : Type}
abbrev ActualMeanPhysicalKeyJan02 (F B : Type) := (F × Fin 2) ⊕ B

def actualMeanPhysicalKeyJan02 : InputRow F B → ActualMeanPhysicalKeyJan02 F B
  | .inl (p,i,_) => .inl (p,i)
  | .inr (b,_) => .inr b

def actualMeanPhysicalColorJan02 (q : ActualMeanPhysicalKeyJan02 F B) (c : Fin 3) :
    InputRow F B :=
  match q with
  | .inl (p,i) => .inl (p,i,c)
  | .inr b => .inr (b,c)

theorem actualMeanPhysicalColorKeyJan02 (q : ActualMeanPhysicalKeyJan02 F B) (c : Fin 3) :
    actualMeanPhysicalKeyJan02 (actualMeanPhysicalColorJan02 q c) = q := by
  cases q with
  | inl a => rcases a with ⟨p,i⟩; rfl
  | inr b => rfl

theorem actualMeanPhysicalSelectedColorJan02 (sf : F → Bool) (sb : B → Bool)
    (q : ActualMeanPhysicalKeyJan02 F B) (c d : Fin 3) :
    physicalAffineSelected sf sb (actualMeanPhysicalColorJan02 q c) =
      physicalAffineSelected sf sb (actualMeanPhysicalColorJan02 q d) := by
  cases q with
  | inl a => rcases a with ⟨p,i⟩; rfl
  | inr b => rfl

theorem actualMeanPhysicalAnchorColorJan02 {Y : Type}
    (fine : F → Y) (noise : B → Y)
    (q : ActualMeanPhysicalKeyJan02 F B) (c d : Fin 3) :
    physicalAffineAnchor fine noise (actualMeanPhysicalColorJan02 q c) =
      physicalAffineAnchor fine noise (actualMeanPhysicalColorJan02 q d) := by
  cases q with
  | inl a => rcases a with ⟨p,i⟩; rfl
  | inr b => rfl

variable [Fintype F] [Fintype B] [Fintype H]
variable {Y Seed : Type} [PseudoMetricSpace Y] [Fintype Y] [Fintype Seed]
variable (sites : Seed → Finset Y) (r : ℝ)
variable (fine : H → F → Y) (noise : H → B → Y)
variable (sf : H → F → Bool) (sb : H → B → Bool)

/-- The literal original selected optional mean roster is a complete
physical-color fiber because selection and actual H200 parent anchor
are independent of the color. This does NOT identify arbitrary
caller-supplied outMean profiles. -/
theorem actualMeanOptionalColorRosterJan02 (h : H)
    (q : ActualMeanPhysicalKeyJan02 F B) (c d : Fin 3) :
    (h,actualMeanPhysicalColorJan02 q c) ∈
      actualOldAnalyticOptionalMeanRoster432
        (fun h => physicalAffineSelected (sf h) (sb h)) sites r fine noise ↔
    (h,actualMeanPhysicalColorJan02 q d) ∈
      actualOldAnalyticOptionalMeanRoster432
        (fun h => physicalAffineSelected (sf h) (sb h)) sites r fine noise := by
  classical
  simp only [actualOldAnalyticOptionalMeanRoster432,Finset.mem_filter,Finset.mem_univ,
    true_and,Prod.fst,Prod.snd]
  rw [actualMeanPhysicalSelectedColorJan02 (sf h) (sb h) q c d,
    actualMeanPhysicalAnchorColorJan02 (fine h) (noise h) q c d]

end Mean

section Determinant
variable {E : Type} [Fintype E] [DecidableEq E]
/-- Erase only scalar colors, retaining the reference/actual case,
original physical starting root, complete ordered node list and length. -/
inductive ActualDetPhysicalKeyJan02 (E : Type) where
  | localPair (i : E)
  | windowTail (reference : Bool) (i x : E) (k : ℕ) (w : Fin k → E)
  | covarianceTail (i : E) (k : ℕ) (w : Fin k → E)

def actualDetPhysicalKeyJan02 : ActualFirstPhysicalDeterminantLabel432 E →
    ActualDetPhysicalKeyJan02 E
  | .localPair i => .localPair i
  | .windowTail ref i x k w =>
      .windowTail ref i.1 x.1 k (fun j=>(w j).1)
  | .covarianceTail i k w =>
      .covarianceTail i.1 k (fun j=>(w j).1)

def actualDetWindowColorVariantJan02 (ref : Bool) (i x : E) (k : ℕ)
    (w : Fin k → E) (a b : Fin 3) (c : Fin k → Fin 3) :
    ActualFirstPhysicalDeterminantLabel432 E :=
  .windowTail ref (i,a) (x,b) k (fun j=>(w j,c j))

def actualDetCovColorVariantJan02 (i : E) (k : ℕ)
    (w : Fin k → E) (a : Fin 3) (c : Fin k → Fin 3) :
    ActualFirstPhysicalDeterminantLabel432 E :=
  .covarianceTail (i,a) k (fun j=>(w j,c j))

theorem actualDetWindowColorKeyJan02 (ref : Bool) (i x : E) (k : ℕ)
    (w : Fin k → E) (a b : Fin 3) (c : Fin k → Fin 3) :
    actualDetPhysicalKeyJan02 (actualDetWindowColorVariantJan02 ref i x k w a b c) =
      .windowTail ref i x k w := rfl

theorem actualDetCovColorKeyJan02 (i : E) (k : ℕ)
    (w : Fin k → E) (a : Fin 3) (c : Fin k → Fin 3) :
    actualDetPhysicalKeyJan02 (actualDetCovColorVariantJan02 i k w a c) =
      .covarianceTail i k w := rfl

/-- Explicit physical ordered closed support; the original starting
site is also the terminal site. Do not move the first R factor
around this rooted trace. -/
theorem actualDetWindowColorReadJan02 (ref : Bool) (i x : E) (k : ℕ)
    (w : Fin k → E) (a b : Fin 3) (c : Fin k → Fin 3) :
    (actualFirstPhysicalDeterminantReads432
      (actualDetWindowColorVariantJan02 ref i x k w a b c)).map Prod.fst =
      i::x::List.ofFn w++[i] := by
  simp [actualDetWindowColorVariantJan02,actualFirstPhysicalDeterminantReads432,
    actualFirstDeterminantRead432,List.map_append,List.map_ofFn,Function.comp_def]

theorem actualDetCovColorReadJan02 (i : E) (k : ℕ)
    (w : Fin k → E) (a : Fin 3) (c : Fin k → Fin 3) :
    (actualFirstPhysicalDeterminantReads432
      (actualDetCovColorVariantJan02 i k w a c)).map Prod.fst =
      i::List.ofFn w++[i] := by
  simp [actualDetCovColorVariantJan02,actualFirstPhysicalDeterminantReads432,
    actualFirstDeterminantRead432,List.map_append,List.map_ofFn,Function.comp_def]

local instance : DecidableEq (ActualFirstPhysicalDeterminantLabel432 E) := Classical.decEq _

/-- Every original color variant of a literal physical closed key,
with one fixed root color reused at the terminal root. -/
def actualDetPhysicalColorFiberJan02 (q : ActualDetPhysicalKeyJan02 E) :
    Finset (ActualFirstPhysicalDeterminantLabel432 E) :=
  match q with
  | .localPair i => { .localPair i }
  | .windowTail ref i x k w =>
      (Finset.univ : Finset (Fin 3 × Fin 3 × (Fin k → Fin 3))).image
        (fun c => actualDetWindowColorVariantJan02 ref i x k w c.1 c.2.1 c.2.2)
  | .covarianceTail i k w =>
      (Finset.univ : Finset (Fin 3 × (Fin k → Fin 3))).image
        (fun c => actualDetCovColorVariantJan02 i k w c.1 c.2)

theorem actualDetPhysicalFiberSelfJan02 (a : ActualFirstPhysicalDeterminantLabel432 E) :
    a ∈ actualDetPhysicalColorFiberJan02 (actualDetPhysicalKeyJan02 a) := by
  classical
  cases a with
  | localPair i => simp [actualDetPhysicalColorFiberJan02,actualDetPhysicalKeyJan02]
  | windowTail ref i x k w =>
      apply Finset.mem_image.mpr
      refine ⟨(i.2,x.2,fun j=>(w j).2),Finset.mem_univ _,?_⟩
      simp [actualDetWindowColorVariantJan02,Prod.eta]
  | covarianceTail i k w =>
      apply Finset.mem_image.mpr
      refine ⟨(i.2,fun j=>(w j).2),Finset.mem_univ _,?_⟩
      simp [actualDetCovColorVariantJan02,Prod.eta]

theorem actualDetPhysicalFiberMemJan02 (a : ActualFirstPhysicalDeterminantLabel432 E)
    (q : ActualDetPhysicalKeyJan02 E) :
    a ∈ actualDetPhysicalColorFiberJan02 q ↔ actualDetPhysicalKeyJan02 a = q := by
  classical
  constructor
  · intro ha
    cases q with
    | localPair i =>
        have he:a=.localPair i:=by
          simpa [actualDetPhysicalColorFiberJan02] using ha
        subst a
        rfl
    | windowTail ref i x k w =>
        obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp ha
        rfl
    | covarianceTail i k w =>
        obtain ⟨c,hc,rfl⟩ := Finset.mem_image.mp ha
        rfl
  · intro he
    rw [←he]
    exact actualDetPhysicalFiberSelfJan02 a

def actualDetPhysicalSaturationJan02
    (S : Finset (ActualFirstPhysicalDeterminantLabel432 E)) :
    Finset (ActualFirstPhysicalDeterminantLabel432 E) :=
  S.biUnion (fun a=>actualDetPhysicalColorFiberJan02 (actualDetPhysicalKeyJan02 a))

theorem actualDetPhysicalSaturationMemJan02
    (S : Finset (ActualFirstPhysicalDeterminantLabel432 E))
    (b : ActualFirstPhysicalDeterminantLabel432 E) :
    b ∈ actualDetPhysicalSaturationJan02 S ↔
      ∃a∈S,actualDetPhysicalKeyJan02 b=actualDetPhysicalKeyJan02 a := by
  simp [actualDetPhysicalSaturationJan02,Finset.mem_biUnion,
    actualDetPhysicalFiberMemJan02]

end Determinant
end Step17Source.Occupied.Marked
