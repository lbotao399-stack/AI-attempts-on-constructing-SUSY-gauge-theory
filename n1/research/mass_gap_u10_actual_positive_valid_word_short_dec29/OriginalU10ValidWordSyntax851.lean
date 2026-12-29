import XuGap.OriginalU10ShortValidRead851
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
namespace XuGap.NativeSchwartz
noncomputable section
/-- Literal pre-OS words are indexed only by admissible ordered
positive-time profiles. Reflection labels live in W, but a reflected
negative-time list need not and must not index a raw OS vector. -/
structure OriginalU10ValidWordChart851 (W:Type) where
  valid : List W→Prop
  empty : valid []
  shift : ℝ→W→W
  scale : ℕ→ℝ
  scale_nonneg : ∀ q,0≤scale q
  epsilon : ℝ
  normAtom : ℕ→OriginalU10ShortAtom851→W
  shift_label : ∀ q T z, normAtom q (originalU10ShortAtomShift851 T z)=shift (T*scale q) (normAtom q z)
  shift_valid : ∀ t:ℝ,0≤t→∀ L:List W,valid L→valid (L.map (shift t))
  prepend_valid : ∀ q L,valid L→valid (normAtom q ⟨false,0⟩::L.map (shift (epsilon*scale q)))
  reflect_prepend_valid : ∀ q L,valid L→valid (normAtom q ⟨true,epsilon⟩::L.map (shift (epsilon*scale q)))
  reflection : W→W
  reflect_label : ∀ q z, reflection (normAtom q z)=normAtom q (originalU10ShortAtomReflect851 z)
variable {W:Type} (G:OriginalU10ValidWordChart851 W)
abbrev OriginalU10ValidIndex851:= {L:List W // G.valid L}
abbrev OriginalU10ValidRaw851:= OriginalU10ValidIndex851 G→₀ ℂ
def originalU10ValidEmpty851:OriginalU10ValidIndex851 G:=⟨[],G.empty⟩
def originalU10ValidFirst851 (q:ℕ)(L:OriginalU10ValidIndex851 G):OriginalU10ValidIndex851 G:=
  ⟨G.normAtom q ⟨false,0⟩::L.val.map (G.shift (G.epsilon*G.scale q)),G.prepend_valid q L.val L.property⟩
def originalU10ValidBack851 (q:ℕ)(L:OriginalU10ValidIndex851 G):OriginalU10ValidIndex851 G:=
  ⟨G.normAtom q ⟨true,G.epsilon⟩::L.val.map (G.shift (G.epsilon*G.scale q)),G.reflect_prepend_valid q L.val L.property⟩
def originalU10ValidShift851 (t:ℝ)(L:OriginalU10ValidIndex851 G):OriginalU10ValidIndex851 G:=
  if h:0≤t then ⟨L.val.map (G.shift t),G.shift_valid t h L.val L.property⟩ else L
-- Negative times are an irrelevant identity extension, never a physical heat read.
def originalU10ValidBasis851 (L:OriginalU10ValidIndex851 G):OriginalU10ValidRaw851 G:=Finsupp.single L 1
def originalU10ValidUnit851:OriginalU10ValidRaw851 G:=originalU10ValidBasis851 G (originalU10ValidEmpty851 G)
def originalU10ValidA851 (q:ℕ):Module.End ℂ (OriginalU10ValidRaw851 G):=
  Finsupp.lmapDomain ℂ ℂ (originalU10ValidFirst851 G q)
def originalU10ValidB851 (q:ℕ):Module.End ℂ (OriginalU10ValidRaw851 G):=
  Finsupp.lmapDomain ℂ ℂ (originalU10ValidBack851 G q)
def originalU10ValidHeat851 (t:ℝ):Module.End ℂ (OriginalU10ValidRaw851 G):=
  Finsupp.lmapDomain ℂ ℂ (originalU10ValidShift851 G t)
@[simp] theorem originalU10ValidA_basis851 (q:ℕ)(L:OriginalU10ValidIndex851 G):
    originalU10ValidA851 G q (originalU10ValidBasis851 G L)=
      originalU10ValidBasis851 G (originalU10ValidFirst851 G q L):=by
  simp [originalU10ValidA851,originalU10ValidBasis851,Finsupp.mapDomain_single]
@[simp] theorem originalU10ValidB_basis851 (q:ℕ)(L:OriginalU10ValidIndex851 G):
    originalU10ValidB851 G q (originalU10ValidBasis851 G L)=
      originalU10ValidBasis851 G (originalU10ValidBack851 G q L):=by
  simp [originalU10ValidB851,originalU10ValidBasis851,Finsupp.mapDomain_single]
@[simp] theorem originalU10ValidHeat_basis851 (t:ℝ)(L:OriginalU10ValidIndex851 G):
    originalU10ValidHeat851 G t (originalU10ValidBasis851 G L)=
      originalU10ValidBasis851 G (originalU10ValidShift851 G t L):=by
  simp [originalU10ValidHeat851,originalU10ValidBasis851,Finsupp.mapDomain_single]
/-- Exact actual one-slab positive normalized label. -/
theorem originalU10ValidFirst_word851 (q:ℕ):
    (originalU10ValidFirst851 G q (originalU10ValidEmpty851 G)).val=
      [G.normAtom q ⟨false,0⟩]:=rfl
/-- B prepend shifts the existing original positive slab by epsilon;
the reflected B label is at epsilon minus its original profile time. -/
theorem originalU10ValidPair_word851 (q:ℕ):
    (originalU10ValidBack851 G q (originalU10ValidFirst851 G q (originalU10ValidEmpty851 G))).val=
      (originalU10ShortPositivePair851 G.epsilon).map (G.normAtom q):=by
  simp [originalU10ValidBack851,originalU10ValidFirst851,originalU10ValidEmpty851,
    originalU10ShortPositivePair851,←G.shift_label,originalU10ShortAtomShift851]
theorem originalU10ValidHeatPair_word851 (q T:ℕ):
    (originalU10ValidShift851 G ((T:ℝ)*G.scale q)
      (originalU10ValidBack851 G q (originalU10ValidFirst851 G q (originalU10ValidEmpty851 G)))).val=
      ((originalU10ShortPositivePair851 G.epsilon).map (originalU10ShortAtomShift851 T)).map (G.normAtom q):=by
  have h:0≤(T:ℝ)*G.scale q:=mul_nonneg (Nat.cast_nonneg T) (G.scale_nonneg q)
  simp only [originalU10ValidShift851,dif_pos h,originalU10ValidPair_word851,List.map_map,Function.comp_def,G.shift_label]
#print axioms originalU10ValidFirst_word851
#print axioms originalU10ValidPair_word851
#print axioms originalU10ValidHeatPair_word851
end
end XuGap.NativeSchwartz
