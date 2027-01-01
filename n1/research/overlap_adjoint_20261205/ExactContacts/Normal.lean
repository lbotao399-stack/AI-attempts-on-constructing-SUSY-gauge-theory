import ExactContacts.ChiralJets

/-!
# Minimum norm in each classical class

The orthogonality here is to the full classically null part of a
grouped slice. It is imposed on the representative itself. Thus two
different lifts of one homogeneous label give the same answer.
-/

noncomputable section
open LatticeGap LatticeDag.Symmetry SectorGap.LocalOrder SectorGap.LocalOrder.Jets
namespace ExactContacts

structure Normal (k : ℕ) (P : Raw) : Prop where
  inside : P ∈ Jets.slice k
  perp : ∀ Z ∈ nulls k, pairing P Z = 0

variable {k : ℕ} {P Q : Raw}

theorem Normal.zero (k : ℕ) : Normal k 0 :=
  ⟨zero_mem _,fun Z _ => by rw [map_zero]; rfl⟩

theorem Normal.add (p : Normal k P) (q : Normal k Q) : Normal k (P + Q) :=
  ⟨add_mem p.inside q.inside,fun Z h => by
    rw [map_add pairing,LinearMap.add_apply,p.perp _ h,q.perp _ h,zero_add]⟩

theorem Normal.smul (c : ℂ) (p : Normal k P) : Normal k (c • P) :=
  ⟨Submodule.smul_mem _ _ p.inside,fun Z h => by
    rw [map_smulₛₗ pairing,LinearMap.smul_apply,p.perp _ h,smul_zero]⟩

theorem Normal.unique (p : Normal k P) (q : Normal k Q) (e : P-Q ∈ classicalZero) : P = Q := by
  have d : P-Q ∈ nulls k := ⟨sub_mem p.inside q.inside,e⟩
  apply sub_eq_zero.mp
  apply definite d.1
  rw [map_sub pairing,LinearMap.sub_apply,p.perp _ d,q.perp _ d,sub_self]

theorem normal_exists (l : List Factor) :
    ∃ P, Normal (wordWeight l) P ∧ classicalZero.mkQ P = classicalZero.mkQ (word l) := by
  obtain ⟨Y,t,u⟩ := solve (wordWeight l) (best (word l))
  refine ⟨best (word l)-Y,⟨sub_mem (best_word l).inside t.1,u⟩,?_⟩
  rw [map_sub,best_class,show classicalZero.mkQ Y = 0 from
    (Submodule.Quotient.mk_eq_zero classicalZero).mpr t.2,sub_zero]

def normalRows : Raw →ₗ[ℂ] Raw := Wick.onLists fun l => (normal_exists l).choose

theorem normal_word (l : List Factor) :
    Normal (wordWeight l) (normalRows (word l)) ∧
      classicalZero.mkQ (normalRows (word l)) = classicalZero.mkQ (word l) := by
  have e : normalRows (word l) = (normal_exists l).choose :=
    Wick.on_letters (fun u => (normal_exists u).choose) l
  rw [e]
  exact (normal_exists l).choose_spec

theorem normal_class (P : Raw) : classicalZero.mkQ (normalRows P) = classicalZero.mkQ P := by
  induction P using by_words with
  | word l => exact (normal_word l).2
  | add P Q u v => rw [map_add,map_add,u,v,map_add]
  | smul c P u => rw [map_smul,map_smul,u,map_smul]

theorem normal_level (h : P ∈ SectorGap.LocalOrder.Jets.level k) : Normal k (normalRows P) := by
  unfold SectorGap.LocalOrder.Jets.level at h
  induction h using Submodule.span_induction with
  | mem U t =>
    obtain ⟨l,rfl,rfl⟩ := t
    exact (normal_word l).1
  | zero => rw [map_zero]; exact .zero _
  | add U V _ _ u v => rw [map_add]; exact u.add v
  | smul c U _ u => rw [map_smul]; exact u.smul c

theorem Normal.fixed (h : Normal k P) : normalRows P = P :=
  (normal_level (slice_le _ h.inside)).unique h
    ((Submodule.Quotient.eq classicalZero).mp (normal_class P))

variable {σ : ℂ →+* ℂ} {T : Raw →ₛₗ[σ] Raw} [RingHomCompTriple σ σ (RingHom.id ℂ)]

theorem Normal.action (p : Normal k P) (s : Stable T) : Normal k (T P) := by
  refine ⟨s.grouped k _ p.inside,fun Z h => ?_⟩
  obtain ⟨Y,t,rfl⟩ := s.preimage k h
  rw [s.metric,p.perp _ t,map_zero]

theorem normal_action (s : Stable T) (P : Raw) : normalRows (T P) = T (normalRows P) := by
  induction P using by_words with
  | word l =>
    apply (normal_level (s.homogeneous _ _ (word_level l))).unique ((normal_word l).1.action s)
    rw [show normalRows (T (word l)) - T (normalRows (word l)) =
      (normalRows (T (word l)) - T (word l)) + (T (word l) - T (normalRows (word l))) by abel]
    apply add_mem
    · exact (Submodule.Quotient.eq classicalZero).mp (normal_class _)
    rw [← map_sub]
    exact s.classical _ ((Submodule.Quotient.eq classicalZero).mp (normal_class _).symm)
  | add U V u v => rw [map_add,map_add,u,v,map_add,map_add]
  | smul c U u => rw [map_smulₛₗ,map_smul,u,map_smul,map_smulₛₗ]

end ExactContacts
