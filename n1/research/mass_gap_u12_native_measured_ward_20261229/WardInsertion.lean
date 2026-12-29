import XuGap.WardGauge

/-! # The full even variation from a primitive product rule -/

noncomputable section
namespace XuGap.Measured.Flow

variable {S R V E X I J : Type*} [CommRing S] [CommRing R]
    [AddCommGroup V] [Module S V] [AddCommGroup E] [Module R E]
    (H : Flow S R V E)

/-- Add the gauge-weight insertion and the spin operator to the derivative. -/
def covariant (force : R) (L : E →ₗ[R] E) : Flow S R V E where
  atPoint := H.atPoint
  dot := H.dot
  value := H.value
  act := {
    toFun := fun x => H.act x + force • H.value x + L (H.value x)
    map_zero' := by simp
    map_add' := by
      intro x y
      simp only [map_add,smul_add]
      abel }
  value_smul := H.value_smul
  act_smul c x := by
    change H.act (c • x) + force • H.value (c • x) + L (H.value (c • x)) =
      H.atPoint c • (H.act x + force • H.value x + L (H.value x)) + H.dot c • H.value x
    rw [H.act_smul,H.value_smul,map_smul,smul_add,smul_add,smul_comm force]
    abel

variable [AddCommGroup X] [Module R X] (P : Frame R X E) (force : R)
    (s : Finset J) (a : J → R) (u v : J → X) (A : I → V →ₗ[S] V)
    (f r df dr w : I → X)

theorem covariant_entry (h : P.Linear)
    (hw : ∀ i, P.drift s a u v (f i) = w i)
    (hv : ∀ i x, H.value (A i x) = P.entry f r i (H.value x))
    (ha : ∀ i x, H.act (A i x) = P.entry f r i (H.act x) + P.entry df dr i (H.value x))
    (i : I) (x : V) :
    (H.covariant force (P.rotation s a u v)).act (A i x) =
      P.entry f r i ((H.covariant force (P.rotation s a u v)).act x) +
      P.entry df (fun k => dr k + w k) i (H.value x) := by
  change H.act (A i x) + force • H.value (A i x) + P.rotation s a u v (H.value (A i x)) =
    P.entry f r i (H.act x + force • H.value x + P.rotation s a u v (H.value x)) + _
  rw [hv,ha,P.rotation_drift h,hw,P.add_entry df dr w h,LinearMap.add_apply,
    map_add,map_add,map_smul]
  abel

/-- No hypothesis on a differentiated multi-source measurement. It follows
from the first jet of each linear entry and of each scalar pair. -/
theorem gauge_action (b : I → I → S) (dn : I → I → R)
    (h : P.Linear) (hw : ∀ i, P.drift s a u v (f i) = w i)
    (hv : ∀ i x, H.value (A i x) = P.entry f r i (H.value x))
    (ha : ∀ i x, H.act (A i x) = P.entry f r i (H.act x) + P.entry df dr i (H.value x))
    (hb : ∀ i j, H.dot (b i j) = P.dotJoint f r df dr dn i j)
    (x : V) (l : List I) :
    (H.covariant force (P.rotation s a u v)).act (packet A b l x) =
      packet (P.entry f r) (H.coeff b) l ((H.covariant force (P.rotation s a u v)).act x) +
      shuffle (packet (P.entry f r) (H.coeff b))
        (variation (P.entry df (fun k => dr k + w k)) (P.gaugePair f r df w dn) (H.value x)) l := by
  let K := H.covariant force (P.rotation s a u v)
  have ej : K.birth b (P.cross f r df (fun k => dr k + w k)) = P.gaugePair f r df w dn := by
    funext i j
    change H.dot (b i j) + P.cross f r df (fun k => dr k + w k) i j = _
    rw [hb,P.gauge_cancel]
  have e := K.act_packet A (P.entry f r) (P.entry df (fun k => dr k + w k)) b
    (P.cross f r df (fun k => dr k + w k)) hv
    (H.covariant_entry P force s a u v A f r df dr w h hw hv ha)
    (P.entry_cross f r df (fun k => dr k + w k)) x l
  rw [ej] at e
  exact e

#print axioms XuGap.Measured.Flow.covariant
#print axioms XuGap.Measured.Flow.covariant_entry
#print axioms XuGap.Measured.Flow.gauge_action

end XuGap.Measured.Flow
