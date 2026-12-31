import ActualHardTwoMarks
import ActualAuthorGeneratedExteriorRead432

/-! Exact source terms BEFORE the first generated Wick transfer. The
raw mark roster carries a scalar coefficient and an ordered physical
spin-slot list, not an already integrated or divided covariance.
Every actual raw strength/bilinear term, including the -6 branch,
survives under the literal hard-two Haar reader. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open Paper.ActualAuthorGeneratedExteriorRead432
open scoped BigOperators

structure RawMarkedTerm (N : ℕ+) where
  scalar : Paper.GaugeField (N*2) → ℂ
  slots : List (Paper.Component N)

def RawMarkedTerm.eval {N : ℕ+} (t : RawMarkedTerm N)
    (U : Paper.GaugeField (N*2)) : Paper.Grassmann N :=
  t.scalar U • (t.slots.map Paper.gluino).prod

def RawMarkedTerm.join {N : ℕ+} (t u : RawMarkedTerm N) : RawMarkedTerm N :=
  ⟨fun U => t.scalar U * u.scalar U,t.slots ++ u.slots⟩

theorem RawMarkedTerm.eval_join {N : ℕ+} (t u : RawMarkedTerm N)
    (U : Paper.GaugeField (N*2)) :
    (t.join u).eval U = t.eval U * u.eval U := by
  simp [RawMarkedTerm.join,RawMarkedTerm.eval,List.map_append,List.prod_append,smul_mul_smul_comm]

/-- Literal coordinate-resolved bilinear has one scalar branch and
all ordered alpha,beta,color branches. It is NOT a sum of products
of a separately averaged pair, and its contact is never removed twice. -/
def markerTerms {N : ℕ+} (m : RawPhysicalMark N) : List (RawMarkedTerm N) :=
  match m with
  | .strength x ρ σ α a =>
    [⟨fun U=>Paper.fieldStrength U x ρ σ a,[(x,α,a)]⟩]
  | .bilinear x u =>
    (⟨fun _=>-6,[]⟩ : RawMarkedTerm N) ::
      ((List.finRange 4).flatMap fun α =>
        (List.finRange 4).flatMap fun β =>
          (List.finRange 3).map fun a =>
            ⟨fun _=>(Paper.chargeConj * ((1/2:ℂ) •
              (1+(if u then 1 else -1 : ℂ) • Paper.gammaFive))) α β,
              [(x,α,a),(x,β,a)]⟩)

def rawTermSum {N : ℕ+} (l : List (RawMarkedTerm N))
    (U : Paper.GaugeField (N*2)) : Paper.Grassmann N :=
  (l.map fun t=> t.eval U).sum

theorem markerTerms_eval {N : ℕ+} (m : RawPhysicalMark N)
    (U : Paper.GaugeField (N*2)) :
    rawTermSum (markerTerms m) U = markGaugeFactor N m U • markHeldSpin N m := by
  cases m with
  | strength x ρ σ α a =>
    simp [rawTermSum,markerTerms,RawMarkedTerm.eval,markGaugeFactor,markHeldSpin]
  | bilinear x u =>
    simp [rawTermSum,markerTerms,RawMarkedTerm.eval,markGaugeFactor,markHeldSpin,
      Paper.latticeField,List.map_flatMap,List.sum_flatMap,List.sum_ofFn,List.finRange,
      sub_eq_add_neg,add_comm]

def wordTerms {N : ℕ+} : List (RawPhysicalMark N) → List (RawMarkedTerm N)
  | [] => [⟨fun _=>1,[]⟩]
  | m::ms => (markerTerms m).flatMap fun t=>(wordTerms ms).map (t.join)

theorem termSum_join {N : ℕ+} (t : RawMarkedTerm N)
    (l : List (RawMarkedTerm N)) (U : Paper.GaugeField (N*2)) :
    rawTermSum (l.map (t.join)) U = t.eval U * rawTermSum l U := by
  induction l with
  | nil => simp [rawTermSum]
  | cons a l ih=>
    simp [rawTermSum,RawMarkedTerm.eval_join,mul_add,←rawTermSum,ih]

theorem rawTermSum_product {N : ℕ+} (a b : List (RawMarkedTerm N))
    (U : Paper.GaugeField (N*2)) :
    rawTermSum (a.flatMap fun t=>b.map (t.join)) U = rawTermSum a U * rawTermSum b U := by
  induction a with
  | nil=>simp [rawTermSum]
  | cons t a ih=>
    simp only [List.flatMap_cons,rawTermSum,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    rw [←rawTermSum,termSum_join,←rawTermSum,ih,←rawTermSum,←rawTermSum,add_mul]

theorem wordTerms_eval {N : ℕ+} (m : List (RawPhysicalMark N))
    (U : Paper.GaugeField (N*2)) :
    rawTermSum (wordTerms m) U = rawPhysicalWord N m U := by
  induction m with
  | nil=>simp [wordTerms,rawTermSum,RawMarkedTerm.eval,rawPhysicalWord]
  | cons a m ih=>
    rw [wordTerms,rawTermSum_product,markerTerms_eval,ih]
    rfl

/-- Canonical physical coefficient of a genuine raw ordered term,
with sign and duplicate spin-slot annihilation inherited from actual
author order, BEFORE any fitted row or rare test. -/
theorem rawTerm_author_coefficient {N : ℕ+} (t : RawMarkedTerm N)
    (U : Paper.GaugeField (N*2)) (S : Finset (Slot N)) :
    XuGap.ActualExteriorCoefficientRead851.actualOutputCoefficient S (authorMap N (t.eval U)) =
      t.scalar U *
        (match XuGap.ActualCanonicalOpenWord851.actualCanonicalOpen (t.slots.map (slotEquiv N)) with
        | none => 0
        | some (z,v) => if v.toFinset=S then z else 0) := by
  rw [RawMarkedTerm.eval,map_smul,map_smul,smul_eq_mul,author_word_coefficient]

/-- Each listed term enters the same undivided fine gauge fiber and
same held spin ordered word, never a product of marker means. -/
theorem rawTerm_fiber {N : ℕ+} (β : ℝ) (c : Paper.SU2→ℝ)
    (t : RawMarkedTerm N) (V : Paper.GaugeField N) :
    fiberIntegral N β c t.eval V =
      fineGaugeCoefficient N β c t.scalar V *
        Paper.berezin (Paper.gaussian (coarseKernel N V)*(t.slots.map Paper.gluino).prod) :=
  actual_fiberGauge_coefficient N β c t.scalar _ V

#print axioms markerTerms_eval
#print axioms wordTerms_eval
#print axioms rawTerm_author_coefficient
#print axioms rawTerm_fiber
end Step17Source.Occupied.HardTwo
