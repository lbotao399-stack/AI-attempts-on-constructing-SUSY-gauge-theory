import CanonicalBlocks.Input
import PhysicalKeys.Numbered

/-! Instantiate the branch list at the solved physical endpoints. The same opening and the same oblique internal matrix feed every branch and both orientations. -/
namespace XuGap.CanonicalBlocks
noncomputable section
open scoped BigOperators
open PhysicalKeys
open OriginalActualThreeListArgumentMatrices948 GroupedPaths
variable {F T : Type} [DecidableEq F] (x : Raw F T)
open ActualWickOrderedRecords851 ActualWickLiteralPathExpansion851 ActualWickTablePolynomial851
open ActualExteriorCoefficientRead851 ActualWickLetterWeight851

variable [Fintype F] (site : F → T) (hx : x.valid site) {h r : ℝ}
    (Pplus J Pminus P M : Matrix F F ℂ)
    {Y : Type} [Fintype Y] [LinearOrder Y] (a : Matrix (ActualSlots F) Y ℂ) (y : Finset Y)

def Raw.read (h : ℝ) :=
  (h:ℂ)^y.card * actualTableRead (fun _ => (Finset.univ : Finset Y).toList) a
    (original Pplus J Pminus P M) (x.pre ++ x.raw.map (inject F)) y

include hx in
theorem Raw.ordered (hh : 0 < h) :
    x.read Pplus J Pminus P M a y h =
    ∑ i, x.factor h i * wordRead a (physicalPair Pplus J Pminus P M) (x.key i) h y :=
  ordered_read (realization Pplus J Pminus P M) Prod.fst Prod.snd x.changes site
    (fun z hz => (hx z hz).2) (fun z hz => (hx z hz).1)
    x.pre x.distinct x.before (before_comparison Pplus J Pminus P M x.pre x.earlier) a hh y

include hx in
theorem Raw.bound (hh : 0 ≤ h) (hr : 0 ≤ r) :
    (∑ i, ‖x.factor h i‖ * r^(x.kept i).length) ≤ x.cost h r :=
  ordered_price (realization (F := F) 0 0 0 0 0) Prod.fst Prod.snd x.changes site
    (fun z hz => (hx z hz).2) (fun z hz => (hx z hz).1) x.pre hh hr

open SignedRows
variable {Ω G Jn : Type} [Fintype G] [Fintype Jn] [LinearOrder (SignedSlot G)]
    {α s q : ℝ} {V : Transfer Ω F G Jn} {D : Ω → Matrix (F ⊕ G) Jn ℂ}
    {Rplus J₀ Rminus P₁ : Ω → Matrix F F ℂ}
    (L : physicalLayers α s q V D Rplus J₀ Rminus P₁)
    {N : ℕ} (e : Fin N ≃ ActualSlots F)

def Raw.source (V : Transfer Ω F G Jn) (D : Ω → Matrix (F ⊕ G) Jn ℂ)
    (Rplus J₀ Rminus P₁ : Ω → Matrix F F ℂ) (h : ℝ) (z : Ω) (out : Finset (SignedSlot G)) :=
  x.read (Rplus z) (J₀ z) (Rminus z) (P₁ z) (V.internal D z)
    (physicalOpen (Rplus z) (J₀ z) (Rminus z) (P₁ z) (V.particleEnd D z) (V.holeEnd D z)) out h

def Raw.numbered (i : x.index) := PhysicalKeys.numbered e (x.key i)

include hx in
theorem Raw.transfer (hh : 0 < h) (z : Ω) (out : Finset (SignedSlot G)) :
    x.source V D Rplus J₀ Rminus P₁ h z out =
    ∑ i, x.factor h i * wordRead ((restrictOpen L.opened e.toEmbedding).read z)
      ((restrictPair L.paired e.toEmbedding).read z) (x.numbered e i) h out := by
  simp_rw [Raw.numbered,transfer_read L e]
  exact x.ordered site hx _ _ _ _ _ _ out hh

end
end XuGap.CanonicalBlocks
#print axioms XuGap.CanonicalBlocks.Raw.read
#print axioms XuGap.CanonicalBlocks.Raw.ordered
#print axioms XuGap.CanonicalBlocks.Raw.bound
#print axioms XuGap.CanonicalBlocks.Raw.source
#print axioms XuGap.CanonicalBlocks.Raw.numbered
#print axioms XuGap.CanonicalBlocks.Raw.transfer
