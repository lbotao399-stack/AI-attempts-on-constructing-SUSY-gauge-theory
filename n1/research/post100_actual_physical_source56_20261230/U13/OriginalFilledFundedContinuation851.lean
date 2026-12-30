import XuGap.FilledTree

/-! Actual positive selected-template funding adapters for #1766.
Each leaf of an outer traversal may choose its continuation
after the full preceding selected-entry trace has been fixed.
This is not multiplication of aggregate input hit bounds. -/
noncomputable section
namespace XuGap.Filled
open scoped BigOperators
variable {Λ : Type} {D : Sheet Λ} {r : ℝ} {E : D.root → Set D.index}

/-- Preassign a fixed nonnegative factor (in particular two for
the actual finite witness of countable positive expansion). -/
theorem Funded.originalScaleRight851 {k : ℕ} {c x : ℝ}
    (h : Funded D r E k c x) (v : ℝ) (hv : 0 ≤ v) :
    Funded D r E k (c*v) (x*v) := by
  induction h with
  | leaf h => exact Funded.leaf (mul_le_mul_of_nonneg_right h hv)
  | shrink _ hy ih => exact Funded.shrink ih (mul_le_mul_of_nonneg_right hy hv)
  | @split J k s a b c cap sub ih =>
    have cap' : ∑ i ∈ s, a i*v ≤ c*v := by
      rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right cap hv
    have h' := Funded.split s (fun i=>a i*v) (fun i=>b i*v) cap' ih
    simpa only [Finset.sum_mul] using h'
  | @hit k c hc z u s t hs ht a b l rr ih₁ ih₂ =>
    have h' := Funded.hit (mul_nonneg hc hv) z u s t hs ht
      (fun i=>a i*v) (fun i=>b i*v) ih₁ ih₂
    simpa only [add_mul,Finset.sum_mul,mul_assoc] using h'

theorem Funded.originalRaiseCap851 {k : ℕ} {c c' x : ℝ}
    (h : Funded D r E k c x) (hc : c ≤ c') :
    Funded D r E k c' x := by
  classical
  have h' : Funded D r E k c'
      (∑ i ∈ ({()} : Finset Unit), x) :=
    Funded.split ({()} : Finset Unit) (fun _=>c) (fun _=>x)
      (by simpa using hc) (fun _ _=>h)
  simpa using h'

/-- The actual adaptive traversal with a continuation at every
terminal physical record. j,d are its fixed subsequent hit
order and uniform cap; the outer phase still uses its original
number of hits k and allowance c. A leaf commits the genuine
nonnegative local template weight before its record-specific
continuation is read. -/
inductive OriginalContinuationFunded851 (D : Sheet Λ) (r : ℝ)
    (E : D.root → Set D.index) (j : ℕ) (d : ℝ) :
    ℕ → ℝ → ℝ → Prop
  | leaf {c x y : ℝ} (hx : 0 ≤ x) (hcap : x ≤ c)
      (next : Funded D r E j d y) :
      OriginalContinuationFunded851 D r E j d 0 c (x*y)
  | shrink {k : ℕ} {c x y : ℝ}
      (h : OriginalContinuationFunded851 D r E j d k c y) (hy : x ≤ y) :
      OriginalContinuationFunded851 D r E j d k c x
  | split {J : Type} {k : ℕ} (s : Finset J) (a b : J → ℝ) {c : ℝ}
      (cap : ∑ i ∈ s, a i ≤ c)
      (sub : ∀ i ∈ s, OriginalContinuationFunded851 D r E j d k (a i) (b i)) :
      OriginalContinuationFunded851 D r E j d k c (∑ i ∈ s, b i)
  | hit {k : ℕ} {c : ℝ} (hc : 0 ≤ c) (z u : D.root) (s t : Finset D.index)
      (hs : (↑s : Set D.index) ⊆ E z) (ht : (↑t : Set D.index) ⊆ D.crossSet u)
      (a b : D.index → ℝ)
      (left : ∀ i ∈ s, OriginalContinuationFunded851 D r E j d k c (a i))
      (right : ∀ i ∈ t, OriginalContinuationFunded851 D r E j d k c (b i)) :
      OriginalContinuationFunded851 D r E j d (k+1) c
        ((∑ i ∈ s, price r 2 (D.x i) * a i) + ∑ i ∈ t, price r 2 (D.x i) * b i)

/-- Append the record-dependent, uniformly funded continuation at
all leaves of the actual outer traversal. Subsequent hit order
adds and genuine chosen caps multiply. No new input hit for an
already integrated subcomponent is introduced. -/
theorem OriginalContinuationFunded851.append {j k : ℕ} {d c x : ℝ}
    (h : OriginalContinuationFunded851 D r E j d k c x) (hd : 0 ≤ d) :
    Funded D r E (k+j) (c*d) x := by
  induction h with
  | @leaf c x y hx hcap next =>
    have h' : Funded D r E j (x*d) (x*y) := by
      simpa only [mul_comm] using (next.originalScaleRight851 x hx)
    simpa only [zero_add] using h'.originalRaiseCap851 (mul_le_mul_of_nonneg_right hcap hd)
  | shrink _ hy ih => exact Funded.shrink ih hy
  | @split J k s a b c cap sub ih =>
    apply Funded.split s (fun i=>a i*d) b
    · rw [←Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right cap hd
    · exact ih
  | @hit k c hc z u s t hs ht a b l rr ih₁ ih₂ =>
    have h' := Funded.hit (mul_nonneg hc hd) z u s t hs ht a b ih₁ ih₂
    have he : k+1+j=k+j+1 := by omega
    rw [he]
    exact h'

#print axioms XuGap.Filled.Funded.originalScaleRight851
#print axioms XuGap.Filled.Funded.originalRaiseCap851
#print axioms XuGap.Filled.OriginalContinuationFunded851.append

end XuGap.Filled
