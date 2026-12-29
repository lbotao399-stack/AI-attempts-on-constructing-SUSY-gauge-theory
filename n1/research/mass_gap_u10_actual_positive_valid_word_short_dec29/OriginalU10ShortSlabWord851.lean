import XuGap.OriginalU10ShortSlabGeometry851
namespace XuGap.NativeSchwartz
noncomputable section
/-- An atom of the original one-label Short slab geometry: flag true means
literal θ-label with reflected original profile, followed by time translation. -/
structure OriginalU10ShortAtom851 where
  reflected:Bool
  shift:ℝ

def originalU10ShortAtomShift851 (t:ℝ)(a:OriginalU10ShortAtom851):OriginalU10ShortAtom851:=
  ⟨a.reflected,a.shift+t⟩
def originalU10ShortAtomReflect851 (a:OriginalU10ShortAtom851):OriginalU10ShortAtom851:=
  ⟨!a.reflected,-a.shift⟩
def originalU10ShortAtomTime851 (a:OriginalU10ShortAtom851)(s:ℝ):ℝ:=
  if a.reflected then a.shift-s else a.shift+s

def originalU10ShortTwoWord851:List OriginalU10ShortAtom851:=
  [⟨true,0⟩,⟨false,0⟩]
def originalU10ShortPositivePair851 (ε:ℝ):List OriginalU10ShortAtom851:=
  [⟨true,ε⟩,⟨false,ε⟩]
def originalU10ShortFourWord851 (ε T:ℝ):List OriginalU10ShortAtom851:=
  [⟨true,-(ε+T)⟩,⟨false,-(ε+T)⟩,⟨true,ε+T⟩,⟨false,ε+T⟩]

def OriginalU10ShortSeparated851 (δ ε:ℝ)(L:List OriginalU10ShortAtom851):Prop:=
  L.Pairwise (fun a b=>∀ s t:ℝ,δ≤s→s≤ε-δ→δ≤t→t≤ε-δ→
    2*δ≤originalU10ShortAtomTime851 b t-originalU10ShortAtomTime851 a s)

theorem originalU10ShortTwoWord_reflect851:
    ([⟨false,0⟩]:List OriginalU10ShortAtom851).reverse.map originalU10ShortAtomReflect851++[⟨false,0⟩]=
      originalU10ShortTwoWord851:=by
  simp [originalU10ShortAtomReflect851,originalU10ShortTwoWord851]

theorem originalU10ShortFourWord_reflect851 (ε T:ℝ):
    ((originalU10ShortPositivePair851 ε).map (originalU10ShortAtomShift851 T)).reverse.map
       originalU10ShortAtomReflect851++(originalU10ShortPositivePair851 ε).map (originalU10ShortAtomShift851 T)=
       originalU10ShortFourWord851 ε T:=by
  simp [originalU10ShortPositivePair851,originalU10ShortAtomShift851,originalU10ShortAtomReflect851,
    originalU10ShortFourWord851]

theorem originalU10ShortTwoWord_separated851 (δ ε:ℝ):
    OriginalU10ShortSeparated851 δ ε originalU10ShortTwoWord851:=by
  simp [OriginalU10ShortSeparated851,originalU10ShortTwoWord851,originalU10ShortAtomTime851]
  intros
  linarith

theorem originalU10ShortFourWord_separated851 (δ ε T:ℝ)(hδ:0<δ)(hT:0≤T):
    OriginalU10ShortSeparated851 δ ε (originalU10ShortFourWord851 ε T):=by
  simp [OriginalU10ShortSeparated851,originalU10ShortFourWord851,originalU10ShortAtomTime851]
  repeat' apply And.intro
  all_goals intros; linarith
#print axioms originalU10ShortTwoWord_reflect851
#print axioms originalU10ShortFourWord_reflect851
#print axioms originalU10ShortTwoWord_separated851
#print axioms originalU10ShortFourWord_separated851
end
end XuGap.NativeSchwartz
