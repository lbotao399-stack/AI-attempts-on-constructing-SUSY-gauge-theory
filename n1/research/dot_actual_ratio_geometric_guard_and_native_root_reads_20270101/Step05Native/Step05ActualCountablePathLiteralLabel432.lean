import ActualCountablePathReadAgreement432

/-! The existing countable physical path read algebra preserves
literal labels whenever its actual primitive shape transports
are identities. This is not inferred from equal signed matrices.
It closes the shape algebra for same fixed raw/flat path labels
in the actual first corrected variable compression. -/
noncomputable section
namespace Step17Source.Occupied.Marked
namespace ActualCountablePathReadAgreement432
variable {I J K Read:Type}{agree:Read→Prop}

/-- Identical actual structural type family, with pointwise literal
identity of the transport, expressed heterogeneously before casting. -/
structure LiteralLabels {A B:ActualCountableColorPath I J Read}
    (h:ActualCountablePathReadAgreement432 A B agree):Prop where
  types:A.Path=B.Path
  labels:∀i j p,HEq (h.shape i j p) p

theorem literal_refl (A:ActualCountableColorPath I J Read):
    LiteralLabels (refl (agree:=agree) A):=⟨rfl,fun _ _ _=>HEq.rfl⟩

private theorem pairHEq {U U' V V':Type}{x:U}{x':U'}{y:V}{y':V'}
    (h1:HEq x x')(h2:HEq y y'):
    HEq (x,y) (x',y'):=by cases h1;cases h2;rfl

private theorem sigmaHEq {E:Type}{A B:E→Type}(h:A=B)(i:E)(p:A i)(q:B i)
    (hp:HEq p q):HEq (Sigma.mk i p) (Sigma.mk i q):=by cases h;cases hp;rfl

private theorem sumInlHEq {A A' B B':Type}(hB:B=B'){p:A}{q:A'}(h:HEq p q):
    HEq (Sum.inl p:A⊕B) (Sum.inl q:A'⊕B'):=by cases hB;cases h;rfl

private theorem sumInrHEq {A A' B B':Type}(hA:A=A'){p:B}{q:B'}(h:HEq p q):
    HEq (Sum.inr p:A⊕B) (Sum.inr q:A'⊕B'):=by cases hA;cases h;rfl

theorem literal_mul {A A':ActualCountableColorPath I J Read}{B B':ActualCountableColorPath J K Read}
    {hA:ActualCountablePathReadAgreement432 A A' agree}
    {hB:ActualCountablePathReadAgreement432 B B' agree}
    (ha:LiteralLabels hA)(hb:LiteralLabels hB):LiteralLabels (hA.mul hB):=by
  constructor
  · funext i j
    change (Σ k:J,A.Path i k×B.Path k j)=(Σ k:J,A'.Path i k×B'.Path k j)
    rw [ha.types,hb.types]
  · intro i j p
    rcases p with ⟨k,pa,pb⟩
    change HEq (Sigma.mk k ((hA.shape i k pa),(hB.shape k j pb)):
      Σ k:J,A'.Path i k×B'.Path k j)
      (Sigma.mk k (pa,pb):Σ k:J,A.Path i k×B.Path k j)
    apply sigmaHEq
    · rw [ha.types,hb.types]
    · exact pairHEq (ha.labels i k pa) (hb.labels k j pb)

theorem literal_add {A A' B B':ActualCountableColorPath I J Read}
    {hA:ActualCountablePathReadAgreement432 A A' agree}
    {hB:ActualCountablePathReadAgreement432 B B' agree}
    (ha:LiteralLabels hA)(hb:LiteralLabels hB):LiteralLabels (hA.add hB):=by
  constructor
  · funext i j
    change (A.Path i j⊕B.Path i j)=(A'.Path i j⊕B'.Path i j)
    rw [ha.types,hb.types]
  · intro i j p
    cases p with
    | inl p=>
      exact sumInlHEq (congrFun (congrFun hb.types i) j).symm (ha.labels i j p)
    | inr p=>
      exact sumInrHEq (congrFun (congrFun ha.types i) j).symm (hb.labels i j p)

theorem literal_scale {A B:ActualCountableColorPath I J Read}(z:ℂ)
    {h:ActualCountablePathReadAgreement432 A B agree}(hh:LiteralLabels h):
    LiteralLabels (h.scale z):=⟨hh.types,hh.labels⟩

theorem literal_adj {A B:ActualCountableColorPath I J Read}
    {h:ActualCountablePathReadAgreement432 A B agree}(hh:LiteralLabels h):
    LiteralLabels h.adj:=by
  constructor
  · funext j i
    exact congrFun (congrFun hh.types i) j
  · intro j i p
    exact hh.labels i j p

theorem literal_pow [DecidableEq I]{A B:ActualCountableColorPath I I Read}
    {h:ActualCountablePathReadAgreement432 A B agree}(hh:LiteralLabels h):
    ∀n:ℕ,LiteralLabels (h.pow n)
  | 0=>literal_refl _
  | n+1=>literal_mul hh (literal_pow hh n)

theorem literal_series(c:ℕ→ℂ){A B:ℕ→ActualCountableColorPath I J Read}
    {h:∀n,ActualCountablePathReadAgreement432 (A n) (B n) agree}
    (hh:∀n,LiteralLabels (h n)):LiteralLabels (series c h):=by
  constructor
  · funext i j
    change (Σ n:ℕ,(A n).Path i j)=(Σ n:ℕ,(B n).Path i j)
    congr 1
    funext n
    exact congrFun (congrFun (hh n).types i) j
  · intro i j p
    rcases p with ⟨n,p⟩
    change HEq (Sigma.mk n ((h n).shape i j p):Σ k:ℕ,(B k).Path i j)
      (Sigma.mk n p:Σ k:ℕ,(A k).Path i j)
    apply sigmaHEq
    · funext k
      exact (congrFun (congrFun (hh k).types i) j).symm
    · exact (hh n).labels i j p

end ActualCountablePathReadAgreement432
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.ActualCountablePathReadAgreement432.literal_mul
#print axioms Step17Source.Occupied.Marked.ActualCountablePathReadAgreement432.literal_series

