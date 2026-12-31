import ChargeLimit.IntrinsicCanonical
import ChargeLimit.IntrinsicSector

/-! A single Wightman sector requires no aggregate bounds and no
regulator sequence. The same six-number algebra applies. -/
noncomputable section
open Paper Filter MeasureTheory
open scoped SchwartzMap Topology InnerProductSpace
namespace ChargeLimit.Intrinsic
open Ordered Physical LatticeWard Tubes Born
variable {R : QuantumTheory} {D E : Data} {L K : Regulators} {B : TestFamily}
variable {z y w u v t : ℂ} {f : Test} {n : ℕ} {α : Fin 2}
open Physical.Moment
variable {M N : Moment.Functional}

lemma at_sector (W : IsWightman R) (k : ℕ) : AtOrder (sector R) (Moment.value R) k := by
  intro u _ _
  rw [sector_moment W,Moment.value_eq (kin W)]
  rfl

lemma positive_channel (W : IsWightman R) (hi : Interacting R)
    (A : Supersymmetry R) (B : TestFamily) :
    ∃ c : Channel B,
      Moment.value R (normWord c.1 (supported.compact c.inside)) ≠ 0 := by
  obtain ⟨β,r,g,hg⟩ := response_countable W (connected_of_interacting _ hi) A B
  refine ⟨(β,⟨r,g⟩),?_⟩
  rw [norm_value (base W)]
  exact pow_ne_zero _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (fun h =>
    hg (Subtype.ext h))))

lemma sector_observed (W : IsWightman R) (hi : Interacting R) (A : Supersymmetry R) :
    Observed (sector R) (Moment.value R) A.z A.y A.w := by
  obtain ⟨B⟩ := test_family_exists
  obtain ⟨c,hc⟩ := positive_channel W hi A B
  exact ⟨at_sector W _,at_sector W _,(two_point_iff W _ _).mpr A.conserved,
    fun hz _ => z_ne W hi A hz,⟨c.1,c.2.1,c.2.2,c.inside,hc⟩,
    fun β _ hg => derivative_value (base W) A β hg,
    fun β _ _ hg => action_value (base W) A β hg⟩

lemma sector_good (W : IsWightman R) (hi : Interacting R)
    (A : Supersymmetry R) (B : TestFamily) :
    ∃ i : Index B, (sample (sector R) i).good := by
  obtain ⟨p,hp⟩ := sector_active W A hi B
  obtain ⟨c,hc⟩ := positive_channel W hi A B
  refine ⟨(p,c),hp,?_⟩
  change c.weight (sector R) ≠ 0
  rwa [Channel.weight,weight2,extract_eq _ (at_sector W 2)]

theorem sector_system (W : IsWightman R) (hi : Interacting R)
    (A : Supersymmetry R) (i : Index B) :
    System (sample (sector R) i) A.z A.y A.w := by
  have hm := sector_observed W hi A
  refine ⟨?_,i.2.balance hm,i.2.relation hm,A.w_ne⟩
  exact (i.1.linear _ _ _).symm.trans (i.1.vanish hm.conserved)

end ChargeLimit.Intrinsic
