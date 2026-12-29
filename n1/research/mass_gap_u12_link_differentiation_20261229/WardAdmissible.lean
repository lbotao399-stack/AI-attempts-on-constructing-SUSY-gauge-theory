import XuGap.WardExterior
import XuGap.WardDomain
import XuGap.MeasuredDeletion
import XuGap.PhysicalIntegral

/-!
# Read an entire measured polynomial in the original finite source law

We keep the raw density and vacuum denominator. No ratio to a
pointwise empty coefficient occurs, even at a change of rank.
-/

noncomputable section
open scoped Matrix BigOperators
open MeasureTheory Finset XuGap.ActualFiniteSU2OverlapU01
open XuGap.OriginalMeasure XuGap.OriginalMeasure.Occupied
namespace XuGap.Measured

variable (r : XuGap.ActualU1FiniteRegulator)

/-- Every row and scalar has a continuous representative on the support. -/
def actualDomain : Domain (physicalFrame r.geometry.n) r.gaugeConfig where
  unit := 1
  empty := fun _ => leftErase_empty _
  row := Covered r
  coeff := Covered r
  row_add := fun h k => covered_add r h k
  row_sub := by
    rintro f g ⟨F,hF,e⟩ ⟨G,hG,d⟩
    exact ⟨_,hF.sub hG,fun U ha => congrArg₂ (· - ·) (e U ha) (d U ha)⟩
  const := fun _ => continuous_covered _ continuous_const
  add := by
    rintro c d ⟨C,hC,e⟩ ⟨D,hD,t⟩
    exact ⟨_,hC.add hD,fun U ha => congrArg₂ (· + ·) (e U ha) (t U ha)⟩
  pair := fun hu hv => covered_dot r hu
    (covered_right r hv (fun _ => charge) (continuous_covered _ continuous_const))

abbrev Word := r.gaugeConfig → Bra r.slots

abbrev state := weighted r (occupiedPhi r)

variable {r} {x : Word r}

/-- Prefixing by the literal ordered occurrence list. -/
theorem Span.prefix {l : List (SourceRow r)} (d : ∀ f ∈ l, Covered r f)
    (hx : Span (actualDomain r) x) :
    Span (actualDomain r) (fun U => letters (atLinks l U) * x U) := by
  induction l with
  | nil => simpa only [atLinks,List.map_nil,letters,List.prod_nil,one_mul] using hx
  | cons f l ih =>
    simp only [links_cons,letters_cons,mul_assoc]
    exact Span.prepend (D := actualDomain r) (u := f) (d f (by simp))
      (ih (fun g hg => d g (List.mem_cons_of_mem _ hg)))

theorem Span.dirac {g : SourceRow r} (hg : Covered r g) (hx : Span (actualDomain r) x) :
    Span (actualDomain r) (fun U => dirac U (g U) (x U)) :=
  Span.equation (g := g) (h := dxRow r g) hg (covered_dx r hg) hx

theorem Span.prefixed_raw (hx : Span (actualDomain r) x)
    (l : List (SourceRow r)) (d : ∀ f ∈ l, Covered r f) :
    RawSum r (fun U => state r U (letters (atLinks l U) * x U)) := by
  induction hx generalizing l with
  | unit =>
    change RawSum r (fun U => state r U (letters (atLinks l U) * 1))
    simp only [mul_one]
    simpa only [show density r (state r) (request l) =
      (fun U => state r U (letters (atLinks l U))) from
        funext (density_letters (state r) l)] using
      (show RawSum r (density r (state r) (request l)) from
        phi_reading r (request l) (request_domain d))
  | zero => simp only [mul_zero,map_zero]; exact .zero
  | @prepend f x hf _ ih =>
    have dt : ∀ g ∈ l ++ [f], Covered r g := by
      intro g hg
      rcases List.mem_append.mp hg with h | h
      · exact d g h
      · rw [List.mem_singleton.mp h]
        exact hf
    change RawSum r (fun U => state r U (letters (atLinks l U) * (gen (f U) * x U)))
    simpa only [letters,atLinks,List.map_append,List.map_cons,List.map_nil,List.prod_append,
      List.prod_cons,List.prod_nil,mul_one,mul_assoc] using ih (l ++ [f]) dt
  | add _ _ ih jh => simp only [mul_add,map_add]; exact .add (ih l d) (jh l d)
  | sub _ _ ih jh => simp only [mul_sub,map_sub]; exact .sub (ih l d) (jh l d)
  | @smul c x hc _ ih =>
    simp only [Algebra.mul_smul_comm,map_smul,smul_eq_mul]
    exact (ih l d).multiply c hc

theorem Span.raw_sum (hx : Span (actualDomain r) x) :
    RawSum r (fun U => state r U (x U)) := by
  simpa only [letters,atLinks,List.map_nil,List.prod_nil,one_mul] using
    hx.prefixed_raw [] (by simp)

/-- The equation holds in the weighted functional even off the active set. -/
theorem state_dirac (U : r.gaugeConfig) (g : Test r.slots) (a : Bra r.slots) :
    state r U (dirac U g a) = 0 := by
  rw [state,phi_source,weighted_apply]
  by_cases ha : gaugeDensity r.beta U = 0
  · rw [scalarWeight,ha,Complex.ofReal_zero,zero_div,zero_mul]
  · rw [dirac_zero U g ha,mul_zero]

#print axioms XuGap.Measured.actualDomain
#print axioms XuGap.Measured.Word
#print axioms XuGap.Measured.state
#print axioms XuGap.Measured.Span.prefix
#print axioms XuGap.Measured.Span.dirac
#print axioms XuGap.Measured.Span.prefixed_raw
#print axioms XuGap.Measured.Span.raw_sum
#print axioms XuGap.Measured.state_dirac

end XuGap.Measured
