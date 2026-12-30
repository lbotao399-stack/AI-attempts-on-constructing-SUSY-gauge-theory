import StripBound.Temporal

/-! Translation of general ordered words. Points off the product of supports contribute zero. -/
noncomputable section
namespace StripBound
open scoped BigOperators
set_option maxHeartbeats 850000
set_option maxRecDepth 4500
set_option synthInstance.maxHeartbeats 160000
open Filter Topology GoT LatticeGap LatticeDag LatticeDag.BoundsSplit
open scoped ComplexConjugate
open LatticeDag.FieldNodes
variable {o : Ops} {G : Points} {S : Schwinger}
variable {u v w z : Word} {p q : Mark} {f g : Test} {U V W : Label}
variable {a b t s δ ℓ ε : ℝ} {x y : E4} {j k m n : ℕ}
variable {θ : Fin 4 → Label → Label}
open MeasureTheory Function
theorem val_ofFn (S : Schwinger) (F : Fin k → Mark) :
    val S (List.ofFn F) = S k (fun j => (F j).1) (fun j => (F j).2) := by
  have a (w : Word) {k : ℕ} (F : Fin k → Mark) (e : w.length = k)
      (h : ∀ j, w.get j = F (Fin.cast e j)) :
      val S w = S k (fun j => (F j).1) (fun j => (F j).2) := by
    subst k
    have z : w.get = F := funext h
    rw [val,z]
  exact a _ F List.length_ofFn (List.get_ofFn F)

theorem val_map (S : Schwinger) (g : Mark → Mark) (w : Word) :
    val S (w.map g) =
      S w.length (fun j => (g (w.get j)).1) (fun j => (g (w.get j)).2) := by
  have a := val_ofFn S (g ∘ w.get)
  rw [← List.map_ofFn,List.ofFn_get] at a
  exact a

theorem ordered_inj {F : Fin k → Test} (h : TimeOrdered F) {x : Fin k → E4}
    (p : (∏ j, F j (x j)) ≠ 0) : Injective x := by
  have e (j : Fin k) : x j ∈ tsupport (F j) :=
    subset_tsupport _ (fun h => p (Finset.prod_eq_zero (Finset.mem_univ j) h))
  intro i j hij
  by_contra hn
  rcases lt_or_gt_of_ne hn with z|z
  · have c := h.2 _ _ z _ (e i) _ (e j)
    rw [hij] at c
    exact (lt_irrefl _) c
  · have c := h.2 _ _ z _ (e j) _ (e i)
    rw [hij] at c
    exact (lt_irrefl _) c

theorem time_shift {F : Fin k → Test} (h : TimeOrdered F) (y : E4) :
    TimeOrdered (fun j => shiftT y (F j)) := by
  refine ⟨fun j => compact_shift (h.1 j) y,?_⟩
  intro i j ij x hx z hz
  have a := h.2 i j ij _ (shiftT_supp hx) _ (shiftT_supp hz)
  simpa only [PiLp.sub_apply,sub_lt_sub_iff_right] using a

theorem point_translate (c : PointClauses S G o) (q : TranslationClause G)
    (V : Fin k → Label) {F : Fin k → Test} (h : TimeOrdered F) (y : E4) :
    S k V (fun j => shiftT y (F j)) = S k V F := by
  rw [c.kernel _ _ _ (time_shift h y),c.kernel _ _ _ h]
  rw [← integral_add_right_eq_self (fun x : Fin k → E4 =>
    G k x V * ∏ j, shiftT y (F j) (x j)) (fun _ => y)]
  apply integral_congr_ae
  refine Eventually.of_forall fun x => ?_
  have a (j : Fin k) : shiftT y (F j) ((x+(fun _ : Fin k => y) : Fin k → E4) j) = F j (x j) := by
    change F j (x j+y-y) = _
    rw [add_sub_cancel_right]
  simp only [a]
  by_cases z : (∏ j, F j (x j)) = 0
  · simp [z]
  exact congrArg (· * (∏ j, F j (x j))) (q _ y x V (ordered_inj h z))

theorem common_shift (c : PointClauses S G o) (q : TranslationClause G)
    (hw : Ordered w) (y : E4) : val S (move y w) = val S w := by
  rw [move,val_map]
  exact point_translate c q (letters w) (in_order hw) y

#print axioms StripBound.val_ofFn
#print axioms StripBound.val_map
#print axioms StripBound.ordered_inj
#print axioms StripBound.time_shift
#print axioms StripBound.point_translate
#print axioms StripBound.common_shift

end StripBound
end
