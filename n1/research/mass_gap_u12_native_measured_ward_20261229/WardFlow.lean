import XuGap.WardVariation

/-!
# Differentiate a whole measurement on one fixed fibre

V may be a space of sections or first jets. The fibre E has no
differentiation operation. The zero-order part of the even equation
is allowed in 'act', so it need not kill constant sections.
-/

noncomputable section
namespace XuGap.Measured

structure Flow (S R V E : Type*) [CommRing S] [CommRing R]
    [AddCommGroup V] [Module S V] [AddCommGroup E] [Module R E] where
  atPoint : S → R
  dot : S → R
  value : V →+ E
  act : V →+ E
  value_smul : ∀ c x, value (c • x) = atPoint c • value x
  act_smul : ∀ c x, act (c • x) = atPoint c • act x + dot c • value x

end XuGap.Measured
namespace XuGap.Measured.Flow

variable {I S R V E : Type*} [CommRing S] [CommRing R]
    [AddCommGroup V] [Module S V] [AddCommGroup E] [Module R E] (H : Flow S R V E)

theorem value_mark (a : I → S) (u : List I → V) (l : List I) :
    H.value (mark a u l) =
      mark (fun i => H.atPoint (a i)) (fun k => H.value (u k)) l := by
  induction l generalizing u with
  | nil => exact map_zero H.value
  | cons i l ih => rw [mark, mark, map_sub, H.value_smul, ih]

theorem act_mark (a : I → S) (u : List I → V) (l : List I) :
    H.act (mark a u l) =
      mark (fun i => H.atPoint (a i)) (fun k => H.act (u k)) l +
      mark (fun i => H.dot (a i)) (fun k => H.value (u k)) l := by
  induction l generalizing u with
  | nil => simp only [mark,map_zero,add_zero]
  | cons i l ih =>
    rw [mark, mark, mark, map_sub, H.act_smul, ih]
    abel

variable (A : I → V →ₗ[S] V) (T Y : I → E →ₗ[R] E) (b : I → I → S) (d : I → I → R)

def coeff (i k : I) : R := H.atPoint (b i k)

/-- The scalar contact is not just the derivative of the fused pair. -/
def birth (i k : I) : R := H.dot (b i k) + d i k

theorem value_packet (hv : ∀ i x, H.value (A i x) = T i (H.value x))
    (x : V) (l : List I) :
    H.value (packet A b l x) = packet T (H.coeff b) l (H.value x) := by
  induction l using (measure (@List.length I)).wf.induction with
  | h l ih =>
    cases l with
    | nil => rw [packet_empty,packet_empty]
    | cons i l =>
      rw [packet_cons,packet_cons,map_add,hv,H.value_mark,
        ih l (show l.length < (i :: l).length by simp)]
      congr 1
      exact mark_local _ l fun k hk =>
        ih k (show k.length < (i :: l).length by simp; omega)

theorem act_packet (hv : ∀ i x, H.value (A i x) = T i (H.value x))
    (ha : ∀ i x, H.act (A i x) = T i (H.act x) + Y i (H.value x))
    (hy : ∀ i k y, Y i (T k y) = d i k • y - T k (Y i y))
    (x : V) (l : List I) :
    H.act (packet A b l x) =
      packet T (H.coeff b) l (H.act x) +
      shuffle (packet T (H.coeff b)) (variation Y (H.birth b d) (H.value x)) l := by
  induction l using (measure (@List.length I)).wf.induction with
  | h l ih =>
    cases l with
    | nil => rw [packet_empty,packet_empty,shuffle,variation,map_zero,add_zero]
    | cons i l =>
      have htail := ih l (show l.length < (i :: l).length by simp)
      have hmark : mark (fun k => H.atPoint (b i k)) (fun k => H.act (packet A b k x)) l =
          mark (H.coeff b i) (fun k => packet T (H.coeff b) k (H.act x) +
            shuffle (packet T (H.coeff b)) (variation Y (H.birth b d) (H.value x)) k) l :=
        mark_local _ l fun k hk =>
          ih k (show k.length < (i :: l).length by simp; omega)
      rw [packet_cons,packet_cons,variation_step _ _ _ _ _ hy,map_add,ha,H.act_mark,
        htail,map_add]
      rw [hmark,mark_add]
      simp only [H.value_packet A T b hv, birth, add_sub_cancel_right]
      abel

#print axioms XuGap.Measured.Flow
#print axioms XuGap.Measured.Flow.value_mark
#print axioms XuGap.Measured.Flow.act_mark
#print axioms XuGap.Measured.Flow.coeff
#print axioms XuGap.Measured.Flow.birth
#print axioms XuGap.Measured.Flow.value_packet
#print axioms XuGap.Measured.Flow.act_packet

end XuGap.Measured.Flow
