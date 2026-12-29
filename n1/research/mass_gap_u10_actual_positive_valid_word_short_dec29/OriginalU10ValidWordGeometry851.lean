import XuGap.OriginalU10ValidWordSyntax851
namespace XuGap.NativeSchwartz
noncomputable section
variable {W:Type}
/-- Actual chronological admissibility in the common positive Euclidean
raw OS domain. Bounds are support interval endpoints for each original
field profile, not new label values. -/
def originalU10TimedValid851 (lo hi:W→ℝ)(L:List W):Prop:=
  (∀ x∈L,0<lo x∧lo x≤hi x) ∧ L.Pairwise (fun x y=>hi x<lo y)
variable (lo hi:W→ℝ) (shift:ℝ→W→W)
 (hlo:∀ t x,lo (shift t x)=lo x+t)
 (hhi:∀ t x,hi (shift t x)=hi x+t)
include hlo hhi in
theorem originalU10TimedShiftValid851 (r:ℝ)(hr:0≤r)(L:List W)
    (h:originalU10TimedValid851 lo hi L):
    originalU10TimedValid851 lo hi (L.map (shift r)):=by
  constructor
  · intro x hx
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hx
    rw [hlo,hhi]
    exact ⟨by linarith [(h.1 a ha).1],by linarith [(h.1 a ha).2]⟩
  · rw [List.pairwise_map]
    exact h.2.imp (fun {_ _} hab=>by rw [hlo,hhi];linarith)
include hlo hhi in
theorem originalU10TimedPrependValid851 (r:ℝ)(hr:0≤r)(L:List W)
    (h:originalU10TimedValid851 lo hi L)(a:W)
    (ha:0<lo a)(hb:lo a≤hi a)(hc:hi a≤r):
    originalU10TimedValid851 lo hi (a::L.map (shift r)):=by
  have hshift:=originalU10TimedShiftValid851 lo hi shift hlo hhi r hr L h
  constructor
  · intro x hx
    rcases List.mem_cons.mp hx with he|he
    · subst x;exact ⟨ha,hb⟩
    · exact hshift.1 _ he
  · rw [List.pairwise_cons]
    refine ⟨?_,hshift.2⟩
    intro x hx
    obtain ⟨w,hw,rfl⟩:=List.mem_map.mp hx
    rw [hlo]
    linarith [(h.1 w hw).1]

variable (scale:ℕ→ℝ)(hs:∀ q,0≤scale q)(ε:ℝ)(hε:0≤ε)
 (normAtom:ℕ→OriginalU10ShortAtom851→W)
 (hShift:∀ q T z,normAtom q (originalU10ShortAtomShift851 T z)=shift (T*scale q) (normAtom q z))
 (hA:∀ q,0<lo (normAtom q ⟨false,0⟩) ∧ lo (normAtom q ⟨false,0⟩)≤hi (normAtom q ⟨false,0⟩)
    ∧ hi (normAtom q ⟨false,0⟩)≤ε*scale q)
 (hB:∀ q,0<lo (normAtom q ⟨true,ε⟩) ∧ lo (normAtom q ⟨true,ε⟩)≤hi (normAtom q ⟨true,ε⟩)
    ∧ hi (normAtom q ⟨true,ε⟩)≤ε*scale q)
 (reflection:W→W)
 (hReflection:∀ q z,reflection (normAtom q z)=normAtom q (originalU10ShortAtomReflect851 z))
/-- True ordered positive-time raw chart from actual original profile
support interval transport. The fixed margin of A/B pays the prepend
validity on every valid positive-time word; no arbitrary negative word
Gram identity. -/
def originalU10TimedChart851:OriginalU10ValidWordChart851 W where
  valid:=originalU10TimedValid851 lo hi
  empty:=by simp [originalU10TimedValid851]
  shift:=shift
  scale:=scale
  scale_nonneg:=hs
  epsilon:=ε
  normAtom:=normAtom
  shift_label:=hShift
  shift_valid:=originalU10TimedShiftValid851 lo hi shift hlo hhi
  prepend_valid q L h:=originalU10TimedPrependValid851 lo hi shift hlo hhi _ (mul_nonneg hε (hs q)) L h _
    (hA q).1 (hA q).2.1 (hA q).2.2
  reflect_prepend_valid q L h:=originalU10TimedPrependValid851 lo hi shift hlo hhi _ (mul_nonneg hε (hs q)) L h _
    (hB q).1 (hB q).2.1 (hB q).2.2
  reflection:=reflection
  reflect_label:=hReflection
#print axioms originalU10TimedShiftValid851
#print axioms originalU10TimedPrependValid851
#print axioms originalU10TimedChart851
end
end XuGap.NativeSchwartz
