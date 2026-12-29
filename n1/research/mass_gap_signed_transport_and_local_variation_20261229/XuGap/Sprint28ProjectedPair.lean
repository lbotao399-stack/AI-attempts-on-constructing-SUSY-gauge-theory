import XuGap.Sprint28IncomingCAR

/-!
The output p,h alphabet of Rotation §4 and Integrand (1).
Use the removal ROW, so restriction to a projection H is composition
on the right. The primary contact is evaluated before any projection.
-/
namespace XuGap.Sprint28.Output

variable {K V E J : Type*} [CommRing K] [AddCommGroup V] [Module K V]
    [AddCommGroup E] [Module K E]

variable (P : V →ₗ[K] V) (C : V → E →ₗ[K] E) (A : (V →ₗ[K] K) → E →ₗ[K] E)
    (proj : ∀ x, P (P x) = P x)
    (car : ∀ r x v, A r (C x v) = r x • v - C x (A r v))
    (cc : ∀ x y v, C x (C y v) = -C y (C x v))
    (aa : ∀ r s v, A r (A s v) = -A s (A r v))

def letter : (V ⊕ (V →ₗ[K] K)) → E →ₗ[K] E
  | .inl x => C (x - P x)
  | .inr r => A (r.comp P)

include proj car in
theorem no_contact (r : V →ₗ[K] K) (x : V) (v : E) :
    A (r.comp P) (C (x - P x) v) = -C (x - P x) (A (r.comp P) v) := by
  rw [car, LinearMap.comp_apply, map_sub, proj, sub_self, map_zero, zero_smul, zero_sub]

include proj car cc aa in
theorem exterior (x y : V ⊕ (V →ₗ[K] K)) (v : E) :
    letter P C A x (letter P C A y v) = -letter P C A y (letter P C A x v) := by
  cases x with
  | inl x =>
    cases y with
    | inl y => exact cc _ _ _
    | inr r => simp only [letter, no_contact P C A proj car, neg_neg]
  | inr r =>
    cases y with
    | inl x => exact no_contact P C A proj car _ _ _
    | inr s => exact aa _ _ _

variable (s : Finset J) (x : J → V) (r : J → V →ₗ[K] K)

/-- p before h. The slot index j records an ordered matrix entry. -/
def graph (d : J → K) (v : E) : E :=
  ∑ j ∈ s, d j • letter P C A (.inl (x j)) (letter P C A (.inr (r j)) v)

/-- Difference relative to the graph already in the reference ket. -/
theorem graph_difference (Y B : J → K) (v : E) :
    graph P C A s x r (fun j => Y j - B j) v + graph P C A s x r B v =
      graph P C A s x r Y v := by
  simp only [graph, ← Finset.sum_add_distrib, sub_smul, sub_add_cancel]

include proj car cc aa in
theorem graph_commutes (d : J → K) (z : V ⊕ (V →ₗ[K] K)) (v : E) :
    letter P C A z (graph P C A s x r d v) =
      graph P C A s x r d (letter P C A z v) := by
  simp only [graph, map_sum, map_smul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [exterior P C A proj car cc aa z, exterior P C A proj car cc aa z,
    map_neg, neg_neg]

include proj car cc aa in
theorem graph_word (d : J → K) (l : List (V ⊕ (V →ₗ[K] K))) (v : E) :
    l.foldr (fun z w => letter P C A z w) (graph P C A s x r d v) =
      graph P C A s x r d (l.foldr (fun z w => letter P C A z w) v) := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rw [List.foldr_cons, List.foldr_cons, ih, graph_commutes P C A proj car cc aa]

end XuGap.Sprint28.Output

#print axioms XuGap.Sprint28.Output.letter
#print axioms XuGap.Sprint28.Output.no_contact
#print axioms XuGap.Sprint28.Output.exterior
#print axioms XuGap.Sprint28.Output.graph
#print axioms XuGap.Sprint28.Output.graph_difference
#print axioms XuGap.Sprint28.Output.graph_commutes
#print axioms XuGap.Sprint28.Output.graph_word
