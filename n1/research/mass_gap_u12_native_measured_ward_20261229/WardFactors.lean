import XuGap.WardFusion

/-!
# The two odd factors and one shared scalar in the measurement

Here the list coefficients use operator order. The phase is in the same
convention, so its scalar pairing is the negative of the left-source
coefficient of the quadratic exponent.
-/

noncomputable section
namespace XuGap.Measured

variable {I R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]

theorem mark_noweight (u : List I → E) (l : List I) :
    mark (fun _ => (0 : R)) u l = 0 := by
  induction l generalizing u with
  | nil => rfl
  | cons i l ih => rw [mark, zero_smul, ih, sub_zero]

/-- No labels means the body alone. -/
def body (x : E) : List I → E
  | [] => x
  | _ :: _ => 0

theorem packet_body (x : E) (l : List I) :
    packet (fun _ => (0 : E →ₗ[R] E)) (fun _ _ => 0) l x = body x l := by
  cases l with
  | nil => rw [packet_empty, body]
  | cons i l => rw [packet_cons, LinearMap.zero_apply, mark_noweight, zero_add, body]

variable (T S : I → E →ₗ[R] E) (b d : I → I → R)

/-- The coefficients of one odd generator exponential. -/
theorem packet_singletons (x : E) (l : List I) :
    packet T (fun _ _ => 0) l x = l.foldr (fun i y => T i y) x := by
  induction l with
  | nil => rw [packet_empty, List.foldr_nil]
  | cons i l ih => rw [packet_cons, mark_noweight, add_zero, ih, List.foldr_cons]

/-- Finite Pfaffian recursion with no division or inverse. -/
def phase (b : I → I → R) (l : List I) : R :=
  packet (fun _ => (0 : R →ₗ[R] R)) b l 1

theorem phase_unit : phase b [] = 1 :=
  packet_empty _ _ _

theorem phase_cons (i : I) (l : List I) :
    phase b (i :: l) = mark (b i) (phase b) l := by
  rw [phase, packet_cons, LinearMap.zero_apply, zero_add]
  rfl

theorem phase_action (x : E) (l : List I) :
    packet (fun _ => (0 : E →ₗ[R] E)) b l x = phase b l • x := by
  induction l using (measure (@List.length I)).wf.induction with
  | h l ih =>
    cases l with
    | nil => rw [packet_empty, phase_unit, one_smul]
    | cons i l =>
      let f : R →ₗ[R] E :=
        { toFun := fun v => v • x
          map_add' := fun _ _ => add_smul _ _ _
          map_smul' := fun s v => mul_smul s v x }
      rw [packet_cons, LinearMap.zero_apply, zero_add, phase_cons]
      change _ = f (mark (b i) (phase b) l)
      rw [mark_map]
      exact mark_local _ l fun k hk =>
        ih k (show k.length < (i :: l).length by simp; omega)

theorem phase_operator (l : List I) :
    packet (fun _ => (0 : E →ₗ[R] E)) b l = phase b l • LinearMap.id := by
  apply LinearMap.ext
  intro x
  exact phase_action b x l

/-- Scalar Pfaffian, creations, and shifted deletions, in that order. -/
def factors (T S : I → E →ₗ[R] E) (b : I → I → R) (x : E) : List I → E :=
  shuffle (fun k => phase b k • (LinearMap.id : E →ₗ[R] E))
    (shuffle (packet T (fun _ _ => 0)) (fun k => packet S (fun _ _ => 0) k x))

theorem factors_packet (h : ∀ i j x, S i (T j x) = d i j • x - T j (S i x))
    (x : E) (l : List I) :
    factors T S b x l = packet (fun i => T i + S i) (fun i j => b i j - d i j) l x := by
  have step : ∀ i (_j : I) x, (T i + S i) ((0 : E →ₗ[R] E) x) =
      (0 : R) • x - (0 : E →ₗ[R] E) ((T i + S i) x) := by simp
  have inner := funext (packet_product T S (fun _ _ => 0) (fun _ _ => 0) d h x)
  rw [factors, inner]
  have e := packet_product (fun _ => (0 : E →ₗ[R] E)) (fun i => T i + S i)
    b (fun i j => (0 : R) + 0 - d i j) (fun _ _ => 0) step x l
  rw [funext (phase_operator (E := E) b)] at e
  simpa only [zero_add, sub_zero, zero_sub, sub_eq_add_neg, neg_zero,
    add_zero] using e

#print axioms XuGap.Measured.mark_noweight
#print axioms XuGap.Measured.body
#print axioms XuGap.Measured.packet_body
#print axioms XuGap.Measured.packet_singletons
#print axioms XuGap.Measured.phase
#print axioms XuGap.Measured.phase_unit
#print axioms XuGap.Measured.phase_cons
#print axioms XuGap.Measured.phase_action
#print axioms XuGap.Measured.phase_operator
#print axioms XuGap.Measured.factors
#print axioms XuGap.Measured.factors_packet

end XuGap.Measured
