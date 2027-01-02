import ActualOldNativeFixedCountableShape432
namespace Step17Source.Occupied.Marked
noncomputable section
set_option quotPrecheck false
set_option maxHeartbeats 1000000
variable {I J K Read:Type}

/-- The original fixed shape maps each complete numbered occurrence
to the very same occurrence, with actual dependent Path type equality.
HEq is needed for the original grouped conditional branches. -/
structure ActualNativeLiteralOccurrenceShape432
    {A B:ActualCountableColorPath I J Read}(h:ActualOldNativeFixedCountableShape432 A B):Prop where
  path_eq:A.Path=B.Path
  occurrence:∀i j p,HEq p (h.shape i j p)
namespace ActualNativeLiteralOccurrenceShape432

theorem path_apply {A B:ActualCountableColorPath I J Read}{h:ActualOldNativeFixedCountableShape432 A B}
    (H:ActualNativeLiteralOccurrenceShape432 h)(i:I)(j:J):
    A.Path i j=B.Path i j:=congrFun (congrFun H.path_eq i) j

theorem refl(A:ActualCountableColorPath I J Read):
    ActualNativeLiteralOccurrenceShape432 (ActualOldNativeFixedCountableShape432.refl A):=
  ⟨rfl,fun _ _ _=>HEq.rfl⟩

theorem sigma_mk_heq {T:Type}{F G:T→Type}(h:F=G)(k:T)
    (p:F k)(q:G k)(he:HEq p q):
    HEq (⟨k,p⟩:Sigma F) (⟨k,q⟩:Sigma G):=by
  subst G
  have hh:p=q:=eq_of_heq he
  subst q
  rfl

theorem prod_mk_heq {A A' B B':Type}(hA:A=A')(hB:B=B')
    (p:A)(p':A')(q:B)(q':B')(hp:HEq p p')(hq:HEq q q'):
    HEq (p,q) (p',q'):=by
  subst A';subst B'
  have hp':p=p':=eq_of_heq hp
  have hq':q=q':=eq_of_heq hq
  subst p';subst q'
  rfl

theorem sum_inl_heq {A A' B B':Type}(hA:A=A')(hB:B=B')
    (p:A)(p':A')(hp:HEq p p'):
    HEq (Sum.inl p:Sum A B) (Sum.inl p':Sum A' B'):=by
  subst A';subst B'
  have hp':p=p':=eq_of_heq hp
  subst p'
  rfl

theorem sum_inr_heq {A A' B B':Type}(hA:A=A')(hB:B=B')
    (p:B)(p':B')(hp:HEq p p'):
    HEq (Sum.inr p:Sum A B) (Sum.inr p':Sum A' B'):=by
  subst A';subst B'
  have hp':p=p':=eq_of_heq hp
  subst p'
  rfl

theorem mul {A A':ActualCountableColorPath I J Read}{B B':ActualCountableColorPath J K Read}
    {hA:ActualOldNativeFixedCountableShape432 A A'}{hB:ActualOldNativeFixedCountableShape432 B B'}
    (ha:ActualNativeLiteralOccurrenceShape432 hA)(hb:ActualNativeLiteralOccurrenceShape432 hB):
    ActualNativeLiteralOccurrenceShape432 (hA.mul hB):=by
  constructor
  · funext i k
    change (Σ j:J,A.Path i j×B.Path j k)=(Σ j:J,A'.Path i j×B'.Path j k)
    rw [ha.path_eq,hb.path_eq]
  · intro i k p
    let e:(fun j:J=>A.Path i j×B.Path j k)=(fun j:J=>A'.Path i j×B'.Path j k):=by rw [ha.path_eq,hb.path_eq]
    exact sigma_mk_heq e p.1 p.2 (hA.shape i p.1 p.2.1,hB.shape p.1 k p.2.2)
      (prod_mk_heq (ha.path_apply i p.1) (hb.path_apply p.1 k) p.2.1 _ p.2.2 _
        (ha.occurrence i p.1 p.2.1) (hb.occurrence p.1 k p.2.2))

theorem add {A A' B B':ActualCountableColorPath I J Read}
    {hA:ActualOldNativeFixedCountableShape432 A A'}{hB:ActualOldNativeFixedCountableShape432 B B'}
    (ha:ActualNativeLiteralOccurrenceShape432 hA)(hb:ActualNativeLiteralOccurrenceShape432 hB):
    ActualNativeLiteralOccurrenceShape432 (hA.add hB):=by
  constructor
  · funext i j
    change (A.Path i j⊕B.Path i j)=(A'.Path i j⊕B'.Path i j)
    rw [ha.path_eq,hb.path_eq]
  · intro i j p
    cases p with
    | inl p=>exact sum_inl_heq (ha.path_apply i j) (hb.path_apply i j) p _ (ha.occurrence i j p)
    | inr p=>exact sum_inr_heq (ha.path_apply i j) (hb.path_apply i j) p _ (hb.occurrence i j p)

theorem scale {A B:ActualCountableColorPath I J Read}{h:ActualOldNativeFixedCountableShape432 A B}
    (ha:ActualNativeLiteralOccurrenceShape432 h)(c d:ℂ):
    ActualNativeLiteralOccurrenceShape432 (h.scale c d):=⟨ha.path_eq,ha.occurrence⟩

theorem adj {A B:ActualCountableColorPath I J Read}{h:ActualOldNativeFixedCountableShape432 A B}
    (ha:ActualNativeLiteralOccurrenceShape432 h):
    ActualNativeLiteralOccurrenceShape432 h.adj:=
  ⟨congrArg (fun f=>fun i j=>f j i) ha.path_eq,fun i j p=>ha.occurrence j i p⟩

theorem pow [DecidableEq I]{A B:ActualCountableColorPath I I Read}{h:ActualOldNativeFixedCountableShape432 A B}
    (ha:ActualNativeLiteralOccurrenceShape432 h):
    ∀k,ActualNativeLiteralOccurrenceShape432 (h.pow k)
  | 0=>refl _
  | k+1=>ha.mul (pow ha k)

theorem series {A B:ℕ→ActualCountableColorPath I J Read}
    (c d:ℕ→ℂ)(h:∀k,ActualOldNativeFixedCountableShape432 (A k) (B k))
    (ha:∀k,ActualNativeLiteralOccurrenceShape432 (h k)):
    ActualNativeLiteralOccurrenceShape432 (ActualOldNativeFixedCountableShape432.series c d h):=by
  constructor
  · funext i j
    change (Σ k:ℕ,(A k).Path i j)=(Σ k:ℕ,(B k).Path i j)
    congr 1
    funext k
    exact (ha k).path_apply i j
  · intro i j p
    have he:(fun k=> (A k).Path i j)=(fun k=>(B k).Path i j):=funext (fun k=>(ha k).path_apply i j)
    exact sigma_mk_heq he p.1 p.2 _ ((ha p.1).occurrence i j p.2)
end ActualNativeLiteralOccurrenceShape432
end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualNativeLiteralOccurrenceShape432.mul
#print axioms Step17Source.Occupied.Marked.ActualNativeLiteralOccurrenceShape432.add
#print axioms Step17Source.Occupied.Marked.ActualNativeLiteralOccurrenceShape432.series
