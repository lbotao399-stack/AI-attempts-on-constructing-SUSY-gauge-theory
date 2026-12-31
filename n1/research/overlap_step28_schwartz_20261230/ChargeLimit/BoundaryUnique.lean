import ChargeLimit.Height
import ChargeLimit.ShiftUnique
import ChargeLimit.Unitary
import ChargeLimit.Countable

/-! The reverse direction of reconstruction. No growth hypothesis is
added to the regularity demanded by the target. At a single order we
can compare just the moments with the corresponding list of labels. -/
noncomputable section
open Paper MeasureTheory
open scoped SchwartzMap
namespace ChargeLimit.Ordered
open Physical

variable {D E : Data} (r : Regular D) (s : Regular E) {k : ℕ}
include r s

theorem ordered_unique {a : Fin k → Paper.Field} (h : ∀ f, values D a f = values E a f)
    (f : 𝓢(Points k,ℂ)) (hf : TimeOrdered f) : D.get a f = E.get a f := by
  rw [(r.provides a).2 f hf,(s.provides a).2 f hf]
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ tsupport f
  · exact congrArg _ (height_unique (r.provides a).1 (s.provides a).1
      (shift_unique r s h zero_lt_one) (y:=x) (hf.2 hx))
  · simp [image_eq_zero_of_notMem_tsupport hx]

theorem agrees_iff_order : Agrees D E k ↔
    ∀ w : Word, w.length = k → D.moment w = E.moment w := by
  constructor
  · rintro he w rfl
    exact he.moment w
  intro he a
  exact ordered_unique r s (fun _ => he _ List.length_ofFn)

theorem agrees_iff : (∀ k, Agrees D E k) ↔ D.moment = E.moment := by
  constructor
  · exact fun he => funext fun w => (he w.length).moment w
  exact fun h _ => (agrees_iff_order r s).2 (fun w _ => congrFun h w)

theorem agrees_iff_countable (B : TestFamily) : (∀ k, Agrees D E k) ↔
    ∀ w : B.Code, D.moment (B.decode w) = E.moment (B.decode w) := by
  rw [agrees_iff r s,funext_iff]
  exact ⟨fun h w => h (B.decode w),B.extend_word (fun w => D.moment w = E.moment w) (fun u v b => isClosed_eq
    (r.word_form b u v).continuous (s.word_form b u v).continuous)⟩

omit r s in
theorem ordered_unitary_iff {T R : QuantumTheory} (V : IsWightman T) (W : IsWightman R) :
    (∀ k, Agrees (sector T) (sector R) k) ↔
      ∃! U : T.H ≃ₗᵢ[ℂ] R.H, Equivalent (base V) (base W) U := by
  rw [agrees_iff (regular V) (regular W),unitary_iff,funext_iff,funext_iff]
  simp only [sector_moment V,sector_moment W]

end ChargeLimit.Ordered
