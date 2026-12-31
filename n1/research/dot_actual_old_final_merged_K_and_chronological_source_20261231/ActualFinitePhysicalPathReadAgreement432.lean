import ActualOldResolvedWickCommonChart432
import ActualThreeListAssignmentReadRegistry432

/-! Exact scalar finite PathMatrix read agreement on the actual
physical O/C constructors. Unlike countable color-block adjoint,
the finite numerical transpose/adjoint preserves the original
read label; it introduces no new gauge transport. -/
namespace Step17Source.Occupied.Marked
open OriginalActualCompletePathMatrix948 OriginalActualThreeListPhysicalPaths851
open OriginalActualThreeListOpenPairPaths851 OriginalOffcapInheritedThreeListPair948
noncomputable section
variable {I J K Read:Type}

structure ActualFinitePathReadAgreement432
    {A B:PathMatrix I J}(ra:ActualPathReadRegistry432 A Read)
    (rb:ActualPathReadRegistry432 B Read)(agree:Read→Prop) where
  shape:∀i j,A.Path i j≃B.Path i j
  reads:∀i j p,ra i j p=rb i j (shape i j p)
  weight:∀i j p,A.weight i j p=B.weight i j (shape i j p)
  coeff:∀i j p,(∀e∈ra i j p,agree e)→A.coef i j p=B.coef i j (shape i j p)

namespace ActualFinitePathReadAgreement432
variable {agree:Read→Prop}
def refl {A:PathMatrix I J}(a:ActualPathReadRegistry432 A Read):
    ActualFinitePathReadAgreement432 a a agree where
  shape _ _:=Equiv.refl _
  reads _ _ _:=rfl
  weight _ _ _:=rfl
  coeff _ _ _ _:=rfl

def mul [Fintype J]{A A':PathMatrix I J}{B B':PathMatrix J K}
    {a:ActualPathReadRegistry432 A Read}{a':ActualPathReadRegistry432 A' Read}
    {b:ActualPathReadRegistry432 B Read}{b':ActualPathReadRegistry432 B' Read}
    (ha:ActualFinitePathReadAgreement432 a a' agree)
    (hb:ActualFinitePathReadAgreement432 b b' agree):
    ActualFinitePathReadAgreement432 (ActualPathReadRegistry432.mul a b)
      (ActualPathReadRegistry432.mul a' b') agree where
  shape i k:=Equiv.sigmaCongrRight (fun j=>Equiv.prodCongr (ha.shape i j) (hb.shape j k))
  reads i k p:=by
    change a i p.1 p.2.1++b p.1 k p.2.2=
      a' i p.1 (ha.shape i p.1 p.2.1)++b' p.1 k (hb.shape p.1 k p.2.2)
    rw [ha.reads,hb.reads]
  weight i k p:=by
    change A.weight i p.1 p.2.1*B.weight p.1 k p.2.2=
      A'.weight i p.1 (ha.shape i p.1 p.2.1)*B'.weight p.1 k (hb.shape p.1 k p.2.2)
    rw [ha.weight,hb.weight]
  coeff i k p hp:=by
    change A.coef i p.1 p.2.1*B.coef p.1 k p.2.2=
      A'.coef i p.1 (ha.shape i p.1 p.2.1)*B'.coef p.1 k (hb.shape p.1 k p.2.2)
    rw [ha.coeff _ _ _ (fun e he=>hp e (List.mem_append.mpr (Or.inl he))),
      hb.coeff _ _ _ (fun e he=>hp e (List.mem_append.mpr (Or.inr he)))]

def transpose {A B:PathMatrix I J}
    {a:ActualPathReadRegistry432 A Read}{b:ActualPathReadRegistry432 B Read}
    (h:ActualFinitePathReadAgreement432 a b agree):
    ActualFinitePathReadAgreement432 a.transpose b.transpose agree where
  shape j i:=h.shape i j
  reads j i p:=h.reads i j p
  weight j i p:=h.weight i j p
  coeff j i p hp:=h.coeff i j p hp

def adj {A B:PathMatrix I J}
    {a:ActualPathReadRegistry432 A Read}{b:ActualPathReadRegistry432 B Read}
    (h:ActualFinitePathReadAgreement432 a b agree):
    ActualFinitePathReadAgreement432 a.adj b.adj agree where
  shape j i:=h.shape i j
  reads j i p:=h.reads i j p
  weight j i p:=h.weight i j p
  coeff j i p hp:=congrArg star (h.coeff i j p hp)

def add {A A' B B':PathMatrix I J}
    {a:ActualPathReadRegistry432 A Read}{a':ActualPathReadRegistry432 A' Read}
    {b:ActualPathReadRegistry432 B Read}{b':ActualPathReadRegistry432 B' Read}
    (ha:ActualFinitePathReadAgreement432 a a' agree)
    (hb:ActualFinitePathReadAgreement432 b b' agree):
    ActualFinitePathReadAgreement432 (a.add b) (a'.add b') agree where
  shape i j:=Equiv.sumCongr (ha.shape i j) (hb.shape i j)
  reads i j p:=by cases p with
    | inl p=>exact ha.reads i j p
    | inr p=>exact hb.reads i j p
  weight i j p:=by cases p with
    | inl p=>exact ha.weight i j p
    | inr p=>exact hb.weight i j p
  coeff i j p hp:=by cases p with
    | inl p=>exact ha.coeff i j p hp
    | inr p=>exact hb.coeff i j p hp

def scale (c:ℂ){A B:PathMatrix I J}
    {a:ActualPathReadRegistry432 A Read}{b:ActualPathReadRegistry432 B Read}
    (h:ActualFinitePathReadAgreement432 a b agree):
    ActualFinitePathReadAgreement432 (ActualPathReadRegistry432.scale c a)
      (ActualPathReadRegistry432.scale c b) agree where
  shape:=h.shape
  reads:=h.reads
  weight:=h.weight
  coeff i j p hp:=congrArg (c*·) (h.coeff i j p hp)

def col {A A':PathMatrix I J}{B B':PathMatrix I K}
    {a:ActualPathReadRegistry432 A Read}{a':ActualPathReadRegistry432 A' Read}
    {b:ActualPathReadRegistry432 B Read}{b':ActualPathReadRegistry432 B' Read}
    (ha:ActualFinitePathReadAgreement432 a a' agree)
    (hb:ActualFinitePathReadAgreement432 b b' agree):
    ActualFinitePathReadAgreement432 (a.col b) (a'.col b') agree where
  shape i j:=by cases j with
    | inl j=>exact ha.shape i j
    | inr j=>exact hb.shape i j
  reads i j p:=by cases j with
    | inl j=>exact ha.reads i j p
    | inr j=>exact hb.reads i j p
  weight i j p:=by cases j with
    | inl j=>exact ha.weight i j p
    | inr j=>exact hb.weight i j p
  coeff i j p hp:=by cases j with
    | inl j=>exact ha.coeff i j p hp
    | inr j=>exact hb.coeff i j p hp

def row {A A':PathMatrix J I}{B B':PathMatrix K I}
    {a:ActualPathReadRegistry432 A Read}{a':ActualPathReadRegistry432 A' Read}
    {b:ActualPathReadRegistry432 B Read}{b':ActualPathReadRegistry432 B' Read}
    (ha:ActualFinitePathReadAgreement432 a a' agree)
    (hb:ActualFinitePathReadAgreement432 b b' agree):
    ActualFinitePathReadAgreement432 (a.row b) (a'.row b') agree:=
  (ha.transpose.col hb.transpose).transpose

def anti {A B:PathMatrix I I}
    {a:ActualPathReadRegistry432 A Read}{b:ActualPathReadRegistry432 B Read}
    (h:ActualFinitePathReadAgreement432 a b agree):
    ActualFinitePathReadAgreement432 a.anti b.anti agree:=
  (h.scale (1/2)).add (h.transpose.scale (-1/2))

/-- The original continuation side predicate depends on the
actual list type only. Identity on the selected branch (or
same-side direct/reversed half label) is computed before reading
any numerical coefficient. -/
def continued (side:I→ActualList){A B:PathMatrix I I}
    {a:ActualPathReadRegistry432 A Read}{b:ActualPathReadRegistry432 B Read}
    (h:ActualFinitePathReadAgreement432 a b agree):
    ActualFinitePathReadAgreement432 (ActualPathReadRegistry432.continued side a) (ActualPathReadRegistry432.continued side b) agree:=by
  classical
  let key:=fun i j=>by
    show (continuedPath side A).Path i j≃(continuedPath side B).Path i j
    by_cases hs:side i=side j
    · simpa [continuedPath,chooseSource,hs] using h.anti.shape i j
    · simpa [continuedPath,chooseSource,hs] using h.shape i j
  exact {
    shape:=key
    reads:=by
      intro i j p
      by_cases hs:side i=side j
      · simpa [key,ActualPathReadRegistry432.continued,continuedPath,chooseSource,hs] using h.anti.reads i j p
      · simpa [key,ActualPathReadRegistry432.continued,continuedPath,chooseSource,hs] using h.reads i j p
    weight:=by
      intro i j p
      by_cases hs:side i=side j
      · simpa [key,continuedPath,chooseSource,hs] using h.anti.weight i j p
      · simpa [key,continuedPath,chooseSource,hs] using h.weight i j p
    coeff:=by
      intro i j p hp
      by_cases hs:side i=side j
      · simpa [key,ActualPathReadRegistry432.continued,continuedPath,chooseSource,hs] using
          h.anti.coeff i j p hp
      · simpa [key,ActualPathReadRegistry432.continued,continuedPath,chooseSource,hs] using
          h.coeff i j p hp }

end ActualFinitePathReadAgreement432
end
end Step17Source.Occupied.Marked
