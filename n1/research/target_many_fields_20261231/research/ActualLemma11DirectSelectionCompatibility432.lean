import ActualLemma11FiniteSelectedComponentPartition432

/-! Original Lemma 11.1 converse assembly, actual cross-component
compatibility. Optional physical key is shared across alternative
variants; original K overlap uses ORIGINAL fine support, not enlarged
support. Suppressed q and every seed-dependent query retain their
actual test sites. All conclusions are structural; vanishing numerical
values do not remove a tested record. Source-only. -/
noncomputable section
namespace Step17Source.Occupied.HardTwo
open XuGap.ActualGeneratedSeedGeometry851
open scoped BigOperators
variable (N M:ℕ+) (L:ℕ)(cutN:Paper.Lattice N)
variable {Seed K Optional : Type}
variable [DecidableEq Seed][DecidableEq K][DecidableEq Optional]

/-- One direct original connected local record bank with actual complete
decorated support for every locally selected key. B/optional choices
are numbered actual labels, not possible values of a branch. -/
structure ActualDirectLocalGasLabel where
  selection:ActualFiniteGasSelection (Seed:=Seed) (K:=K) (Optional:=Optional)
  read:ActualSelectedGasKey selection→ActualOutputDecoratedRead N M

def actualDirectLocalSupport
    (A:ActualDirectLocalGasLabel N M (Seed:=Seed) (K:=K) (Optional:=Optional)):
    Finset (NativeSite M.val):=by
  classical
  exact Finset.univ.biUnion
    (fun i=>projectedDecoratedSupport N M L cutN (A.read i))

theorem actualDirectRead_mem
    (A:ActualDirectLocalGasLabel N M (Seed:=Seed) (K:=K) (Optional:=Optional))
    (i:ActualSelectedGasKey A.selection)(x:NativeSite M.val)
    (hx:x∈projectedDecoratedSupport N M L cutN (A.read i)):
    x∈actualDirectLocalSupport N M L cutN A:=by
  classical
  exact Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,hx⟩

theorem actualDirectFineRead_mem
    (A:ActualDirectLocalGasLabel N M (Seed:=Seed) (K:=K) (Optional:=Optional))
    (i:ActualSelectedGasKey A.selection)(x:FSite N)
    (hx:x∈decoratedSupport N (A.read i).fine):
    compoundNativeParent N M L cutN x∈actualDirectLocalSupport N M L cutN A:=
  actualDirectRead_mem N M L cutN A i _ (actualProjectedFineReadMem N M L cutN _ _ hx)

variable (A B:ActualDirectLocalGasLabel N M (Seed:=Seed) (K:=K) (Optional:=Optional))

/-- Literal common physical key cannot recur in disjoint direct
components, even with different exclusive variants. The fixed actual
anchor is part of every variant's complete reads. -/
theorem actualDisjointDirectKeyUnique
    (anchor:ActualGasFactorKey Seed K Optional→NativeSite M.val)
    (hA:∀i:ActualSelectedGasKey A.selection,anchor i.1∈projectedDecoratedSupport N M L cutN (A.read i))
    (hB:∀i:ActualSelectedGasKey B.selection,anchor i.1∈projectedDecoratedSupport N M L cutN (B.read i))
    (hDisj:Disjoint (actualDirectLocalSupport N M L cutN A) (actualDirectLocalSupport N M L cutN B)):
    Disjoint (actualGasSelectedBank A.selection) (actualGasSelectedBank B.selection):=by
  classical
  rw [Finset.disjoint_left]
  intro k ha hb
  exact (Finset.disjoint_left.mp hDisj)
    (actualDirectRead_mem N M L cutN A ⟨k,ha⟩ _ (hA ⟨k,ha⟩))
    (actualDirectRead_mem N M L cutN B ⟨k,hb⟩ _ (hB ⟨k,hb⟩))

/-- Actual K compatibility across components: ORIGINAL fine support
contains a shared physical site => actual projected integration support
overlap. No demand that K enlarged supports within one component be
disjoint. -/
theorem actualDisjointDirectKOriginal
    (original:K→Finset (FSite N))
    (i:ActualSelectedGasKey A.selection)(j:ActualSelectedGasKey B.selection)
    (ki kj:K)(hi:i.1=.inr (.inl ki))(hj:j.1=.inr (.inl kj))
    (hA:original ki⊆decoratedSupport N (A.read i).fine)
    (hB:original kj⊆decoratedSupport N (B.read j).fine)
    (hDisj:Disjoint (actualDirectLocalSupport N M L cutN A) (actualDirectLocalSupport N M L cutN B)):
    Disjoint (original ki) (original kj):=by
  rw [Finset.disjoint_left]
  intro x hx hy
  exact (Finset.disjoint_left.mp hDisj)
    (actualDirectFineRead_mem N M L cutN A i x (hA hx))
    (actualDirectFineRead_mem N M L cutN B j x (hB hy))

/-- One selected q test at its ORIGINAL fine site x, including the
case it is suppressed in a local decision, cannot be suppressed by
a selected K housed in another disjoint direct component. No q
predicate for an unselected optional key is introduced here. -/
theorem actualDisjointDirectQNotSuppressedOutside
    (original:K→Finset (FSite N))
    (qsite:Optional→FSite N)
    (q:Optional)(k:K)
    (i:ActualSelectedGasKey A.selection)(j:ActualSelectedGasKey B.selection)
    (hi:i.1=.inr (.inr q))(hj:j.1=.inr (.inl k))
    (hQuery:qsite q∈decoratedSupport N (A.read i).fine)
    (hK:original k⊆decoratedSupport N (B.read j).fine)
    (hDisj:Disjoint (actualDirectLocalSupport N M L cutN A) (actualDirectLocalSupport N M L cutN B)):
    qsite q∉original k:=by
  intro hx
  exact (Finset.disjoint_left.mp hDisj)
    (actualDirectFineRead_mem N M L cutN A i _ hQuery)
    (actualDirectFineRead_mem N M L cutN B j _ (hK hx))

/-- The same suppression query may be inside the indivisible
mandatory B product rather than an optional q vertex. Its actual
original fine-site read still forces the suppressing K into the
same component; no extra optional q label is created. -/
theorem actualDisjointDirectBQueryNotSuppressedOutside
    (original:K→Finset (FSite N))(x:FSite N)(b:Seed)(k:K)
    (i:ActualSelectedGasKey A.selection)(j:ActualSelectedGasKey B.selection)
    (hi:i.1=.inl b)(hj:j.1=.inr (.inl k))
    (hQuery:x∈decoratedSupport N (A.read i).fine)
    (hK:original k⊆decoratedSupport N (B.read j).fine)
    (hDisj:Disjoint (actualDirectLocalSupport N M L cutN A) (actualDirectLocalSupport N M L cutN B)):
    x∉original k:=by
  intro hx
  exact (Finset.disjoint_left.mp hDisj)
    (actualDirectFineRead_mem N M L cutN A i _ hQuery)
    (actualDirectFineRead_mem N M L cutN B j _ (hK hx))

/-- True selected seed B halo meets a retained output query or
failed/negative branch test: they cannot live in disjoint local
components. This uses actual query site, not numerical activity
vanishing or an unselected possible trigger. -/
theorem actualDisjointDirectSeedQuery
    (i:ActualSelectedGasKey A.selection)(j:ActualSelectedGasKey B.selection)
    (b:Seed)(hj:j.1=.inl b)(x:NativeSite M.val)
    (hQuery:x∈(A.read i).output)
    (hB:x∈projectedDecoratedSupport N M L cutN (B.read j))
    (hDisj:Disjoint (actualDirectLocalSupport N M L cutN A) (actualDirectLocalSupport N M L cutN B)):
    False:=
  (Finset.disjoint_left.mp hDisj)
    (actualDirectRead_mem N M L cutN A i x (actualProjectedOutputReadMem N M L cutN _ _ hQuery))
    (actualDirectRead_mem N M L cutN B j x hB)

end Step17Source.Occupied.HardTwo
#print axioms Step17Source.Occupied.HardTwo.actualDisjointDirectKeyUnique
#print axioms Step17Source.Occupied.HardTwo.actualDisjointDirectKOriginal
#print axioms Step17Source.Occupied.HardTwo.actualDisjointDirectQNotSuppressedOutside
#print axioms Step17Source.Occupied.HardTwo.actualDisjointDirectSeedQuery
