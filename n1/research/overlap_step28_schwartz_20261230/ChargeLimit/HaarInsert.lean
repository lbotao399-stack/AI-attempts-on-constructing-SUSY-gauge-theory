import ChargeLimit.ContactPositive

/-! Replace a family of distinct fine links. All index sets may have
arbitrary size here. Only the integration theorems use finiteness. -/
noncomputable section
open Paper MeasureTheory Filter Set
open scoped Topology
namespace ChargeLimit.Haar
variable {D E : Type}

open scoped Classical

abbrev Links (E : Type) := E → SU2

def put (p : D ↪ E) (U : Links E) (V : Links D) (e : E) : SU2 :=
  if h : e ∈ range p then V h.choose else U e

lemma put_at (p : D ↪ E) (U : Links E) (V : Links D) (d : D) :
    put p U V (p d) = V d := by
  rw [put,dif_pos (mem_range_self d)]
  congr 1
  exact p.injective (mem_range_self (f:=p) d).choose_spec

lemma put_away (p : D ↪ E) (U : Links E) (V : Links D) {e : E} (h : e ∉ range p) :
    put p U V e = U e := by rw [put,dif_neg h]

lemma put_continuous (p : D ↪ E) :
    Continuous (fun z : Links E × Links D => put p z.1 z.2) := by
  apply continuous_pi
  intro e
  by_cases he : e ∈ range p
  · simp only [put,dif_pos he]
    exact (continuous_apply _).comp continuous_snd
  simp only [put,dif_neg he]
  exact (continuous_apply _).comp continuous_fst

lemma put_mul (p : D ↪ E) (U : Links E) (V : Links D) :
    put p U ((U ∘ p) * V) = U * put p 1 V := by
  funext e
  by_cases he : e ∈ range p
  · obtain ⟨d,rfl⟩ := he
    simp only [Pi.mul_apply,put_at,Function.comp_apply]
  rw [Pi.mul_apply,put_away _ _ _ he,put_away _ _ _ he,Pi.one_apply,mul_one]

end ChargeLimit.Haar
