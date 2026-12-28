import LocalBounds.WeakPacket
import LocalBounds.PolyImage
import LocalBounds.SpinSmears
/-! A single compact-test spin law on the common domain suffices for
the finite rotation orbits of all regular forms. -/
noncomputable section
open Filter Topology MeasureTheory Set
open scoped InnerProductSpace ComplexConjugate
namespace XuGap
open Compose Continuum
set_option maxHeartbeats 1100000
set_option synthInstance.maxHeartbeats 140000
set_option maxRecDepth 4000

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {D : Submodule ℂ H} {s : Sector D} {m : Motion s} {g : Generators m}
    {Λ : Type*} {F : PointFamily m Λ} {q : Charges g F.grade}

def Compose.spinCompactTest (h : SL2) (f : hookTests.compact) : hookTests.compact :=
  ⟨spinTestFunction h f,spin_test_compact h f.property⟩

theorem Compose.spin_compact_packet (h : SL2) (a : Packet) (n : ℕ) :
    spinCompactTest h ⟨_,a.valid hookTests n⟩ = ⟨_,(spinPacket h a).valid hookTests n⟩ :=
  Subtype.ext (spin_packet_probe h a n)

def Compose.smearTurns (F : PointFamily m Λ) (q : Charges g F.grade)
    (h : SL2) (U : H ≃ₗᵢ[ℂ] H) : Prop :=
  ∀ a, ∃ (k : ℕ) (l : Fin k → Λ) (c : Fin k → ℂ),
    (∀ i, F.parity (l i) = F.parity a) ∧
    ∀ (f : hookTests.compact) (u v x y : D), U u = (x:H) → U v = (y:H) →
      ⟪u,(F.read g q.positive hookTests a f).act v⟫_ℂ =
        ∑ i, c i * ⟪x,(F.read g q.positive hookTests (l i) (spinCompactTest h f)).act y⟫_ℂ

variable {h : SL2} {U : H ≃ₗᵢ[ℂ] H}

theorem Compose.turns_from_tests (reg : regularOnCore F)
    (loc : F.Local g q.positive hookTests) (turn : smearTurns F q h U) :
    turnsFamily F U := by
  intro a
  obtain ⟨k,l,c,hp,hc⟩ := turn a
  refine ⟨k,l,c,hp,fun u v x y hx hy => ?_⟩
  let b := Packet.standard
  refine tendsto_nhds_unique (weak_label (q:=q) reg loc b a u v)
    ((tendsto_finset_sum Finset.univ fun i _ =>
      (weak_label (q:=q) reg loc (spinPacket h b) (l i) x y).const_mul (c i)).congr' ?_)
  filter_upwards with n
  rw [hc _ _ _ _ _ hx hy,spin_compact_packet]

theorem Compose.turns_iff (reg : regularOnCore F) (loc : F.Local g q.positive hookTests)
    (motion : ∀ x v, m.U x (U v) = U (m.U (spinTest h x) v)) :
    turnsFamily F U ↔ smearTurns F q h U := by
  refine ⟨?_,turns_from_tests reg loc⟩
  intro turn a
  obtain ⟨k,l,c,hp,hc⟩ := turn a
  refine ⟨k,l,c,hp,?_⟩
  intro f u v x y hx hy
  let φ := F.build g q.positive hookTests loc
  let L (t : Spacetime) := (hookTests.val f t : ℂ) *
      (φ.point a).form (m.move t u) (m.move t v)
  have ch : (∫ t, L (spinTest h t)) = ∫ t, L t :=
    (spin_volume h).integral_comp' (f := (spinTest h).toHomeomorph.toMeasurableEquiv) L
  change ⟪u,φ.smear a f v⟫_ℂ = ∑ i, c i * ⟪x,φ.smear (l i) (spinCompactTest h f) y⟫_ℂ
  simp only [φ.weak,← integral_const_mul]
  rw [← integral_finset_sum _ (fun i _ => (φ.integrable (l i) (spinCompactTest h f) x y).const_mul (c i))]
  refine ch.symm.trans (integral_congr_ae ?_)
  filter_upwards with t
  have hu : U (m.move (spinTest h t) u) = (m.move t x:H) :=
    (motion t u).symm.trans (congrArg (m.U t) hx)
  have hv : U (m.move (spinTest h t) v) = (m.move t y:H) :=
    (motion t v).symm.trans (congrArg (m.U t) hy)
  have reg' (b : Λ) (r w : D) : (φ.point b).form r w = (F.point b).form r w :=
    (reg b r w).symm
  change (hookTests.val f (spinTest h t) : ℂ) *
      (φ.point a).form (m.move (spinTest h t) u) (m.move (spinTest h t) v) = _
  simp only [reg',hc _ _ _ _ hu hv,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  exact mul_left_comm _ _ _

#print axioms XuGap.Compose.spin_compact_packet
#print axioms XuGap.Compose.turns_from_tests
#print axioms XuGap.Compose.turns_iff
end XuGap
