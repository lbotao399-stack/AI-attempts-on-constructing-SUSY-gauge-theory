import XuGap.WardPacket

/-! # Passage of an odd equation through every joint coefficient -/

noncomputable section
namespace XuGap.Measured

variable {I R E F : Type*} [CommRing R] [AddCommGroup E] [Module R E]
    [AddCommGroup F] [Module R F]
variable (T : I → E →ₗ[R] E) (b : I → I → R) (a : I → R)
    (L : E →ₗ[R] E)

/-- Acting at a selected measured letter of a nonempty word. The negative
of the pair-of-marks term is what cancels when the equation is moved. -/
theorem mark_packet (i : I) (l : List I) (x : E) :
    mark a (fun k => packet T b k x) (i :: l) =
    a i • packet T b l x - T i (mark a (fun k => packet T b k x) l) +
      mark (b i) (mark a (fun k => packet T b k x)) l := by
  rw [mark]
  simp only [packet_cons, mark_add]
  rw [← mark_map a, mark_swap a (b i)]
  abel

/-- The full left hand side has the equation at the far left.
The sign on the untouched input counts all external odd letters. -/
theorem packet_pass (h : ∀ i x, L (T i x) = a i • x - T i (L x))
    (l : List I) (x : E) :
    L (packet T b l x) = mark a (fun k => packet T b k x) l +
      grade (fun k => packet T b k (L x)) l := by
  induction l using (measure (@List.length I)).wf.induction with
  | h l ih =>
    cases l with
    | nil => simp [packet_empty, mark, grade]
    | cons i l =>
      have shorter (k : List I) (hk : k.length < l.length) :=
        ih k (show k.length < (i :: l).length by simp; omega)
      rw [packet_cons, map_add, h, ih l (show l.length < (i :: l).length by simp), mark_map, mark_local (b i) l shorter,
        mark_add, mark_grade, mark_packet]
      rw [grade_head]
      simp only [grade_sign, packet_cons, map_add]
      split_ifs <;> simp only [map_neg, neg_add] <;> abel

/-- Integration by parts with all measured and internal positions retained.
No nonzero value of the functional on the unit is required. -/
theorem packet_ward (h : ∀ i x, L (T i x) = a i • x - T i (L x))
    (ω : E →ₗ[R] F) (hw : ∀ x, ω (L x) = 0) (l : List I) (x : E) :
    mark a (fun k => ω (packet T b k x)) l +
      (-1 : R) ^ l.length • ω (packet T b l (L x)) = 0 := by
  have e := hw (packet T b l x)
  rwa [packet_pass T b a L h, grade_pow R, map_add, mark_map, map_smul] at e

#print axioms XuGap.Measured.mark_packet
#print axioms XuGap.Measured.packet_pass
#print axioms XuGap.Measured.packet_ward

end XuGap.Measured
