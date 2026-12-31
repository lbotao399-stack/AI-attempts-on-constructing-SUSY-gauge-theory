import TensorJets.Result

/-! # Linear equations on arbitrary ordered words -/

noncomputable section
namespace FieldBasis
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000

open Filter Topology Function LatticeGap

section
open LatticeDag LatticeDag.Xi
open Module
variable {X Y I : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]

/-! A finite consistency test for vector equations without limits of individual entries -/

theorem few_rows [FiniteDimensional ℂ X] (A : I → X →ₗ[ℂ] Y) (b : I → Y) :
    (∃ x, ∀ i, A i x = b i) ↔
      ∀ m ≤ finrank ℂ X + 1, ∀ u : Fin m → I, ∃ x, ∀ j, A (u j) x = b (u j) := by
  constructor
  · rintro ⟨x,h⟩ _ _ u
    exact ⟨x,fun j => h (u j)⟩
  intro h
  let q : I × Dual ℂ Y → Dual ℂ X := fun p => p.2 ∘ₗ A p.1
  let y : I × Dual ℂ Y → ℂ := fun p => p.2 (b p.1)
  obtain ⟨m,u,t,_,d⟩ := DerivativeFields.determining q y
  obtain ⟨x,g⟩ := h m t (Prod.fst ∘ u)
  have a := d x fun j => congrArg (u j).2 (g j)
  refine ⟨x,fun i => ?_⟩
  apply Module.eval_apply_injective ℂ
  exact LinearMap.ext fun L => a (i,L)

abbrev Stream := ℕ → ℕ → ℂ

def negligible : Submodule ℂ Stream where
  carrier := {u | Tiny u}
  zero_mem' := Split.Tiny.zero
  add_mem' a b := Tiny.add a b
  smul_mem' c _ a := Split.Tiny.smul a c

theorem few_streams [FiniteDimensional ℂ X] (A : I → X →ₗ[ℂ] Stream) (b : I → Stream) :
    (∃ x, ∀ p, Tiny fun i N => b p i N - A p x i N) ↔
      ∀ m ≤ finrank ℂ X + 1, ∀ u : Fin m → I, ∃ x, ∀ j,
        Tiny fun i N => b (u j) i N - A (u j) x i N := by
  let L := fun t => negligible.mkQ ∘ₗ A t
  have e (p : I) (x : X) :
      (Tiny fun i N => b p i N - A p x i N) ↔ L p x = negligible.mkQ (b p) :=
    (Submodule.Quotient.eq negligible (x := b p) (y := A p x)).symm.trans eq_comm
  simp only [e]
  exact few_rows L (fun t => negligible.mkQ (b t))

end

section
open XuGap.ActualFiniteSU2OverlapU01
open LatticeDag.Symmetry
open scoped ContDiff
variable {n : ℕ} {P Q : Raw} {μ ν : Fin 4}
open GoT hiding eps
open LatticeDag LatticeDag.OneMap DerivativeFields TotalJets
variable {tr : Trajectory} {R : Renormalization tr} {F : Fam} {γ : List (Fin 4)}
variable {V W : Label} {i N : ℕ} {m k : ℕ}
variable {q : ℕ → Module.End ℂ Label} {J : ℕ → Renormalization tr}
variable {b : Raw →ₗ[ℂ] Label}
open TensorJets

/-! Linearity and test differentiation with arbitrary left and right spectators -/

open LatticeGap.Xi (tests Word SepA partialT)
open LatticeDag.Xi LatticeDag.Ordered LatticeDag.FieldNodes
variable {P₀ : Programme} {A : Renormalization P₀.tr} {s : Selection P₀.R}
variable {C : Fin 4 → Label} {δ : Module.End ℂ Label}
variable {f g h : Test} {l u w : Word Label} {z : ℂ}


theorem slot_add (A : Renormalization P₀.tr) (i N : ℕ) (l w : Word Label)
    (f : Test) (V W : Label) :
    corrAO A i N (l ++ (V+W,f)::w) =
      corrAO A i N (l ++ (V,f)::w) + corrAO A i N (l ++ (W,f)::w) := by
  unfold corrAO
  rw [← Compact.expect_add _ _
    (good_word (P := P₀) (R' := A) i N (l ++ (V,f)::w))
    (good_word (P := P₀) (R' := A) i N (l ++ (W,f)::w))]
  congr 1
  funext U
  simp only [List.map_append,List.map_cons,List.prod_append,List.prod_cons,fieldAO_add,
    Pi.add_apply,add_mul,mul_add]

theorem slot_mul (A : Renormalization P₀.tr) (i N : ℕ) (l w : Word Label)
    (f : Test) (z : ℂ) (V : Label) :
    corrAO A i N (l ++ (z • V,f)::w) = z * corrAO A i N (l ++ (V,f)::w) := by
  unfold corrAO
  rw [← Compact.expect_smul]
  congr 1
  funext U
  simp only [List.map_append,List.map_cons,List.prod_append,List.prod_cons,fieldAO_smul,
    Pi.smul_apply,smul_mul_assoc,mul_smul_comm]

theorem slot_der (h : Compatible A) (i N : ℕ) (l w : Word Label)
    (f : Test) (μ : Fin 4) (V : Label) :
    corrAO A i N (l ++ (D μ V,f)::w) = -corrAO A i N (l ++ (V,dt μ f)::w) := by
  rw [← neg_one_mul,← slot_mul]
  unfold corrAO
  congr 1
  funext U
  simp only [List.map_append,List.map_cons,List.prod_append,List.prod_cons,h.ordered,
    fieldAO_smul]
  rw [neg_one_smul]

theorem slot_zero (A : Renormalization P₀.tr) (i N : ℕ) (l w : Word Label) (f : Test) :
    corrAO A i N (l ++ (0,f)::w) = 0 := by
  simpa only [zero_smul,zero_mul] using slot_mul A i N l w f 0 0

/-! A plateau is still a plateau after any single test support shrinks -/

open LatticeGap.Xi (tests Word SepA partialT)
open LatticeDag.Xi LatticeDag.Ordered LatticeDag.FieldNodes
variable {P₀ : Programme} {A : Renormalization P₀.tr} {s : Selection P₀.R}
variable {C : Fin 4 → Label} {δ : Module.End ℂ Label}
variable {f g h : Test} {l u w : Word Label} {z : ℂ}


theorem disjoint_change {L T : List Test} {f' : Test} (s : tsupport f' ⊆ tsupport f)
    (a : ∀ x ∈ L ++ f::T, Disjoint (tsupport h) (tsupport x)) :
    ∀ x ∈ L ++ f'::T, Disjoint (tsupport h) (tsupport x) := by
  intro x hx
  rcases List.mem_append.mp hx with v|v
  · exact a x (List.mem_append_left _ v)
  rcases List.mem_cons.mp v with rfl|u
  · exact (a f (by simp)).mono_right s
  exact a x (List.mem_append_right _ (List.mem_cons.mpr (.inr u)))

theorem sep_change (L T : List Test) {f' : Test} (s : tsupport f' ⊆ tsupport f)
    (a : SepA (L ++ f::T)) : SepA (L ++ f'::T) := by
  induction L with
  | nil =>
    obtain ⟨c,d,e⟩ := RingSplit.sepA_cons.mp a
    apply RingSplit.sepA_cons.mpr
    exact ⟨IsCompact.of_isClosed_subset c (isClosed_tsupport _) s,fun x hx =>
      (d x hx).mono_left s,e⟩
  | cons u L ih =>
    obtain ⟨c,d,e⟩ := RingSplit.sepA_cons.mp a
    exact RingSplit.sepA_cons.mpr ⟨c,disjoint_change s d,ih e⟩

theorem plate_left {g' : Test} {T : List Test}
    (a : Plateau g h T) (s : tsupport g' ⊆ tsupport g) : Plateau g' h T := by
  obtain ⟨O,u,v,e⟩ := a.one
  exact ⟨sep_change [] T s a.sep,a.cpt,⟨O,u,s.trans v,e⟩,a.away⟩

theorem plate_right {f' : Test}
    (a : Plateau g h (tests (l ++ (V,f)::w))) (W : Label) (s : tsupport f' ⊆ tsupport f) :
    Plateau g h (tests (l ++ (W,f')::w)) := by
  simp only [tests,List.map_append,List.map_cons] at a ⊢
  exact ⟨sep_change (g :: tests l) (tests w) s a.sep,a.cpt,a.one,disjoint_change s a.away⟩

/-! Response functionals with arbitrary unmarked words -/

open LatticeGap.Xi (tests Word SepA partialT)
open LatticeDag.Xi LatticeDag.Ordered LatticeDag.FieldNodes
variable {P₀ : Programme} {A : Renormalization P₀.tr} {s : Selection P₀.R}
variable {C : Fin 4 → Label} {δ : Module.End ℂ Label}
variable {f g h : Test} {l u w : Word Label} {z : ℂ}


def responses : Submodule ℂ (Word Label → ℂ) where
  carrier := {B |
    (∀ (l w : Word Label) f V W, B (l ++ (V+W,f)::w) = B (l ++ (V,f)::w) + B (l ++ (W,f)::w)) ∧
    (∀ (l w : Word Label) f (z : ℂ) V, B (l ++ (z • V,f)::w) = z * B (l ++ (V,f)::w)) ∧
    (∀ (l w : Word Label) f μ V, B (l ++ (D μ V,f)::w) = -B (l ++ (V,dt μ f)::w))}
  zero_mem' := by simp
  add_mem' := by
    rintro B H ⟨a,b,c⟩ ⟨d,e,k⟩
    simp only [Set.mem_setOf_eq,Pi.add_apply,a,b,c,d,e,k,mul_add]
    exact ⟨fun _ _ _ _ _ => by ring, fun _ _ _ _ _ => trivial, fun _ _ _ _ _ => by ring⟩
  smul_mem' := by
    rintro z B ⟨a,b,c⟩
    simp only [Set.mem_setOf_eq,Pi.smul_apply,smul_eq_mul,a,b,c]
    exact ⟨fun _ _ _ _ _ => by ring, fun _ _ _ _ _ => by ring, fun _ _ _ _ _ => by ring⟩

theorem corr_mem (a : Compatible A) (i N : ℕ) (u : Word Label) :
    (fun w => corrAO A i N (u ++ w)) ∈ responses := by
  refine ⟨fun l w f V W => ?_,fun l w f z V => ?_,fun l w f μ V => ?_⟩
  · simp only [← List.append_assoc,slot_add]
  · simp only [← List.append_assoc,slot_mul]
  simp only [← List.append_assoc,slot_der a]

theorem corr_plain (a : Compatible A) (i N : ℕ) :
    corrAO A i N ∈ responses := corr_mem a i N []

theorem flux_mem (a : Compatible A) (s : Selection P₀.R) (C : Fin 4 → Label)
    (V : Label) (g h : Test) (i N : ℕ) :
    (fun l => flux A s C V g h l i N) ∈ responses := by
  have a' := Submodule.sum_mem responses (t := Finset.univ)
    (fun μ _ => corr_mem a (s.p i) (s.c N) [(C μ,partialT μ h),(V,g)])
  exact a'

end

#print axioms FieldBasis.few_rows
#print axioms FieldBasis.Stream
#print axioms FieldBasis.negligible
#print axioms FieldBasis.few_streams
#print axioms FieldBasis.slot_add
#print axioms FieldBasis.slot_mul
#print axioms FieldBasis.slot_der
#print axioms FieldBasis.slot_zero
#print axioms FieldBasis.disjoint_change
#print axioms FieldBasis.sep_change
#print axioms FieldBasis.plate_left
#print axioms FieldBasis.plate_right
#print axioms FieldBasis.responses
#print axioms FieldBasis.corr_mem
#print axioms FieldBasis.corr_plain
#print axioms FieldBasis.flux_mem

end FieldBasis
end
