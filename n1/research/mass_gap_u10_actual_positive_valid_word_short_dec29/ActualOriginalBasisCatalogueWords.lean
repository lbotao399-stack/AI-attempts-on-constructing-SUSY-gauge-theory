import XuGap.ActualOriginalBasisWords
noncomputable section
open Set Filter Topology
namespace XuGap.NativeSchwartz
variable {H ι J:Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
 {S:JointSpectrum H} (F:ContinuumFields S.resolution ι) (b:J→ι)
 (M:ι→OriginalU06HeatFamily851 S)
 (hM:∀ i f,(F.smear i f).act=originalU06ActualSmear851 (M i) f)
 (f:ℕ→SpaceTest) (hf:∀ n,HasCompactSupport (⇑(f n):Momentum→ℂ))
 (hF:∀ g:SpaceTest,HasCompactSupport (⇑g:Momentum→ℂ)→
      ∃ e:ℕ→ℕ,Tendsto (fun n=>f (e n)) atTop (𝓝 g))
def actualOriginalCatalogueAtom (a:J×ℕ):F.fields univ:=
  actualOriginalBasisAtom F b (a.1,⟨f a.2,hf a.2⟩)
def actualOriginalCatalogueWord (l:List (J×ℕ)):S.resolution.smooth:=
  F.word (l.map (actualOriginalCatalogueAtom F b f hf))
include hM hF in
/-- A finite original physical basis word is approximated by literal
words from the countable compact test catalogue, in all original
energy seminorms. Induct through the true graph-continuous fields. -/
theorem actualOriginalBasisWord_catalogue (l:List (J×ActualPhysicalCompactTest)):
    ∃ e:ℕ→List (J×ℕ),
      actualOriginalGraphConverges (S:=S) (fun n=>actualOriginalCatalogueWord F b f hf (e n))
        (actualOriginalBasisWord F b l):=by
  induction l with
  | nil=>
    refine ⟨fun _=>[],?_⟩
    intro r
    simp [actualOriginalCatalogueWord,actualOriginalBasisWord,ContinuumFields.word]
  | cons a l ih=>
    obtain ⟨j,g⟩:=a
    obtain ⟨e,he⟩:=hF g.val g.property
    obtain ⟨q,hq⟩:=ih
    refine ⟨fun n=>(j,e n)::q n,?_⟩
    have h:=actualOriginalWordGraphStep (M (b j)) he hq
    intro r
    have hG:=h r
    change Tendsto (fun n=>S.resolution.pieces.p r
      ((F.smear (b j) (f (e n))).act (actualOriginalCatalogueWord F b f hf (q n))-
        (F.smear (b j) g.val).act (actualOriginalBasisWord F b l))) atTop (𝓝 0)
    simp_rw [hM]
    exact hG
#print axioms actualOriginalBasisWord_catalogue
end XuGap.NativeSchwartz
