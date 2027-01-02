import n1.research.u07_literal_observer_mass_20270102.ActualTiltGeometry
import n1.research.u07_literal_observer_mass_20270102.DirectPathGeometry

noncomputable section
open scoped Matrix BigOperators
open Finset
namespace U07ActualTiltSource
open XuGap.ActualFiniteSU2OverlapU01
variable {n : ℕ} [NeZero n]

/-! Exact original Euclidean lift ball B_{2R0}(x), rather than
the earlier coordinate-box superset. Its integer displacement is
the four digits q_a−2R0 in the cube of side 4R0+1. The strict
periodicBox injection identifies the actual physical ball whenever
that cube (and required fixed-width enlargement) injects. -/
abbrev ActualBallDigit (R : ℕ) := Fin 4 → Fin (4*R+1)

def actualEuclideanLiftSite (x : Site n) (R : ℕ) (q : ActualBallDigit R) : Site n :=
  (U07LiteralObserver.nativeSiteEquiv n).symm
    (fun a => (ZMod.finEquiv n).symm
      (U07DirectPathGeometry.periodicBox n
        (fun b => ((coord x b).val : ZMod n) - (2*R:ℕ)) q a))

def actualEuclideanLiftCriterion (R : ℕ) (q : ActualBallDigit R) : Prop :=
    (∑ a : Fin 4, (((q a).val : ℤ) - (2*R:ℕ))^2) ≤ ((2*R:ℕ):ℤ)^2

/-- Exact displacement after lifting and only then reducing to the
actual physical wrapped coordinate. -/
theorem actualEuclideanLiftSite_coord (x : Site n) (R : ℕ)
    (q : ActualBallDigit R) (a : Fin 4) :
    ZMod.finEquiv n (coord (actualEuclideanLiftSite x R q) a) =
      ((coord x a).val : ZMod n) + ((q a).val : ZMod n) - (2*R:ℕ) := by
  have h := congrArg (fun f : Fin 4 → Fin n => f a)
    ((U07LiteralObserver.nativeSiteEquiv n).apply_symm_apply
      (fun b => (ZMod.finEquiv n).symm
        (U07DirectPathGeometry.periodicBox n
          (fun c => ((coord x c).val : ZMod n) - (2*R:ℕ)) q b)))
  change coord (actualEuclideanLiftSite x R q) a =
    (ZMod.finEquiv n).symm (U07DirectPathGeometry.periodicBox n
      (fun b => ((coord x b).val : ZMod n) - (2*R:ℕ)) q a) at h
  rw [h,RingEquiv.apply_symm_apply]
  unfold U07DirectPathGeometry.periodicBox U07DirectPathGeometry.shiftedCoord
  abel

theorem actualEuclideanLiftSite_injective (x : Site n) (R : ℕ)
    (hN : 4*R+1 ≤ n) :
    Function.Injective (actualEuclideanLiftSite x R) := by
  intro q q' h
  apply U07DirectPathGeometry.periodicBox_injective n
    (fun b => ((coord x b).val : ZMod n) - (2*R:ℕ)) hN
  funext a
  have he := congrArg (fun y : Site n => ZMod.finEquiv n (coord y a)) h
  rw [actualEuclideanLiftSite_coord,actualEuclideanLiftSite_coord] at he
  have h0 : ((coord x a).val : ZMod n) + ((q a).val : ZMod n) =
      ((coord x a).val : ZMod n) + ((q' a).val : ZMod n) := by
    have e := congrArg (fun z : ZMod n => z + (2*R:ℕ)) he
    simpa only [sub_add_cancel] using e
  have h1 : ((q a).val : ZMod n) = ((q' a).val : ZMod n) := add_left_cancel h0
  change ((q a).val : ZMod n) + _ = ((q' a).val : ZMod n) + _
  rw [h1]

def actualEuclideanLiftBall (R : ℕ) (x : Site n) : Finset (Site n) := by
  classical
  exact ((Finset.univ : Finset (ActualBallDigit R)).filter
    (actualEuclideanLiftCriterion R)).image (actualEuclideanLiftSite x R)

theorem actualEuclideanLiftBall_mem (R : ℕ) (x y : Site n) :
    y ∈ actualEuclideanLiftBall R x ↔
      ∃ q : ActualBallDigit R,actualEuclideanLiftCriterion R q ∧
        actualEuclideanLiftSite x R q = y := by
  classical
  simp [actualEuclideanLiftBall]

theorem actualEuclideanLiftBall_card (R : ℕ) (x : Site n) :
    (actualEuclideanLiftBall R x).card ≤ (4*R+1)^4 := by
  classical
  unfold actualEuclideanLiftBall
  refine Finset.card_image_le.trans ((Finset.card_filter_le _ _).trans_eq ?_)
  simp only [Finset.card_univ,ActualBallDigit,Fintype.card_fun,Fintype.card_fin]

/-- Every positive face with at least one of its ORIGINAL four
physical vertices in the true Euclidean B_{2R0}. -/
def actualEuclideanFaceMeets (R : ℕ) (x : Site n) (p : PositiveFace n) : Prop :=
  p.1∈actualEuclideanLiftBall R x ∨
  advance p.1 p.2.val.1∈actualEuclideanLiftBall R x ∨
  advance p.1 p.2.val.2∈actualEuclideanLiftBall R x ∨
  advance (advance p.1 p.2.val.1) p.2.val.2∈actualEuclideanLiftBall R x

def actualEuclideanFaceRoster (R : ℕ) (x : Site n) : Finset (PositiveFace n) := by
  classical
  exact Finset.univ.filter (actualEuclideanFaceMeets R x)

theorem actualEuclideanFaceRoster_mem (R : ℕ) (x : Site n) (p : PositiveFace n) :
    p∈actualEuclideanFaceRoster R x ↔ actualEuclideanFaceMeets R x p := by
  classical
  simp [actualEuclideanFaceRoster]

def retreatActual (x : Site n) (a : Fin 4) : Site n :=
  (if a=0 then x.1-1 else x.1,
   if a=1 then x.2.1-1 else x.2.1,
   if a=2 then x.2.2.1-1 else x.2.2.1,
   if a=3 then x.2.2.2-1 else x.2.2.2)

theorem retreatActual_advance (x : Site n) (a : Fin 4) :
    retreatActual (advance x a) a=x := by
  have ha : ∀ k : Fin 4,k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by decide
  rcases ha a with rfl | rfl | rfl | rfl <;> simp [retreatActual,advance]

abbrev ActualFaceOrientation := {a : Fin 4 × Fin 4 // a.1<a.2}

def actualFaceFromVertex (y : Site n) (p : ActualFaceOrientation) (k : Fin 4) :
    PositiveFace n :=
  (if k=0 then y else if k=1 then retreatActual y p.val.1
    else if k=2 then retreatActual y p.val.2
    else retreatActual (retreatActual y p.val.2) p.val.1,p)

/-- Each physical site is incident to at most 24 labelled positive
faces (6 orientations × 4 vertices), even if a short torus identifies
some of those labels. Hence the deterministic Euclidean roster has
the actual polynomial count, no separate extensive root sum. -/
theorem actualEuclideanFaceRoster_card (R : ℕ) (x : Site n) :
    (actualEuclideanFaceRoster R x).card ≤ 24*(4*R+1)^4 := by
  classical
  let J := (actualEuclideanLiftBall R x).product
    ((Finset.univ : Finset ActualFaceOrientation).product (Finset.univ : Finset (Fin 4)))
  let f : Site n × (ActualFaceOrientation × Fin 4) → PositiveFace n :=
    fun a => actualFaceFromVertex a.1 a.2.1 a.2.2
  have hs : actualEuclideanFaceRoster R x ⊆ J.image f := by
    intro p hp
    have he := (actualEuclideanFaceRoster_mem R x p).mp hp
    unfold actualEuclideanFaceMeets at he
    rcases p with ⟨y,p⟩
    rcases he with hy|hy|hy|hy
    · exact Finset.mem_image.mpr ⟨(y,p,0),by simp [J,hy],by simp [f,actualFaceFromVertex]⟩
    · refine Finset.mem_image.mpr ⟨(advance y p.val.1,p,1),by simp [J,hy],?_⟩
      simp [f,actualFaceFromVertex,retreatActual_advance]
    · refine Finset.mem_image.mpr ⟨(advance y p.val.2,p,2),by simp [J,hy],?_⟩
      simp [f,actualFaceFromVertex,retreatActual_advance]
    · refine Finset.mem_image.mpr ⟨(advance (advance y p.val.1) p.val.2,p,3),
        by simp [J,hy],?_⟩
      simp [f,actualFaceFromVertex,retreatActual_advance]
  have hor : Fintype.card ActualFaceOrientation=6 := by decide
  calc
    _ ≤ J.card := (Finset.card_le_card hs).trans Finset.card_image_le
    _ = 24*(actualEuclideanLiftBall R x).card := by
      have hc₁ : J.card = (actualEuclideanLiftBall R x).card *
          ((Finset.univ : Finset ActualFaceOrientation).product
            (Finset.univ : Finset (Fin 4))).card :=
        Finset.card_product _ _
      have hc₂ : ((Finset.univ : Finset ActualFaceOrientation).product
          (Finset.univ : Finset (Fin 4))).card = 24 := by
        calc
          _ = (Finset.univ : Finset ActualFaceOrientation).card *
              (Finset.univ : Finset (Fin 4)).card := Finset.card_product _ _
          _ = 24 := by rw [Finset.card_univ,Finset.card_univ,hor,Fintype.card_fin]
      rw [hc₁,hc₂,Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (actualEuclideanLiftBall_card R x)


#print axioms U07ActualTiltSource.actualEuclideanLiftSite_coord
#print axioms U07ActualTiltSource.actualEuclideanLiftSite_injective
#print axioms U07ActualTiltSource.actualEuclideanLiftBall_mem
#print axioms U07ActualTiltSource.actualEuclideanLiftBall_card
#print axioms U07ActualTiltSource.actualEuclideanFaceRoster_mem
#print axioms U07ActualTiltSource.actualEuclideanFaceRoster_card
end U07ActualTiltSource
