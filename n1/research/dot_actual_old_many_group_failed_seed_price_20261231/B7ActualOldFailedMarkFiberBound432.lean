import B7ActualOldFailedGuardMarkOwnerJoin432
import OriginalActualChosenSeedSector851

/-! Actual old failed marked occurrence count at a REAL flagged
site on the native periodic lattice. Uses the existing exact
native ballCard (not an arbitrary metric population bound).
Distinct selected external occurrences at each physical root have
the fixed p bound from original evaluated disjoint groups. -/
namespace Step17Source.Occupied.Marked
open XuGap.ActualMicroscopicRowsU01 XuGap.ActualGeneratedSeedGeometry851
open XuGap.ActualFiniteSU2OverlapU01
open XuGap.ActualNativeFaceSelectorBall851
open scoped BigOperators
noncomputable section
variable {n : ℕ} [NeZero n]
variable {A : Type} [Fintype A]
variable (D : ActualOldStartupFlagGeometry432 (n:=n))

theorem actualOldFailedMarkFiberBound432
    (root : A → NativeSite n)
    (flag : A → OldOriginalFlag432 D)
    (r p : ℕ)
    (hroot : ∀ x : NativeSite n, Fintype.card {a : A // root a=x} ≤ p)
    (hgeom : ∀ a : A, nativeSupDist (toNativeSite (flag a).val) (root a) ≤ r)
    (f : OldOriginalFlag432 D) :
    Fintype.card {a : A // flag a=f} ≤ p*(2*r+1)^4 := by
  classical
  let B := actualSiteBall r (toNativeSite f.val)
  let g : {a : A // flag a=f} → B := fun a =>
    ⟨root a.val, distInBall r _ _ (by
      have h:=hgeom a.val
      rw [a.property] at h
      exact h)⟩
  have hc (x : B) : Fintype.card {a : {a : A // flag a=f} // g a=x} ≤ p := by
    let e : {a : {a : A // flag a=f} // g a=x} → {a : A // root a=x.val} :=
      fun a => ⟨a.val.val, congrArg Subtype.val a.property⟩
    have he : Function.Injective e := by
      intro a b hab
      apply Subtype.ext
      apply Subtype.ext
      exact congrArg Subtype.val hab
    exact (Fintype.card_le_of_injective e he).trans (hroot x.val)
  calc
    _ = Fintype.card (Σ x : B, {a : {a : A // flag a=f} // g a=x}) :=
      (Fintype.card_congr (Equiv.sigmaFiberEquiv g)).symm
    _ = ∑ x : B, Fintype.card {a : {a : A // flag a=f} // g a=x} :=
      Fintype.card_sigma
    _ ≤ ∑ _x : B, p := Finset.sum_le_sum (fun x _ => hc x)
    _ = p*B.card := by simp [mul_comm]
    _ ≤ p*(2*r+1)^4 := Nat.mul_le_mul_left p (ballCard r (toNativeSite f.val))

/-- The original one-group-per-root evaluation and distinct
external occurrence labels within that group pay hroot without
counting the number of groups or the number of raw path choices. -/
theorem actualOldOneGroupRootCard432 {G : Type} (root : A → NativeSite n)
    (group : A → G) (p : ℕ) (ordinal : A → Fin p)
    (hgroup : ∀ a b, root a=root b → group a=group b)
    (hdistinct : ∀ a b, group a=group b → ordinal a=ordinal b → a=b)
    (x : NativeSite n) :
    Fintype.card {a : A // root a=x} ≤ p := by
  classical
  let e : {a : A // root a=x} → Fin p := fun a => ordinal a.val
  have he : Function.Injective e := by
    intro a b h
    apply Subtype.ext
    exact hdistinct a.val b.val (hgroup a.val b.val (a.property.trans b.property.symm)) h
  simpa using Fintype.card_le_of_injective e he

/-- Count all ACTUALLY selected failures in one component, using
only its actually visited original flag sites, not all possible
flags in the volume. -/
theorem actualOldSelectedFailedMarkCount432
    (root : A → NativeSite n) (flag : A → OldOriginalFlag432 D)
    (r p : ℕ)
    (hroot : ∀ x : NativeSite n, Fintype.card {a : A // root a=x} ≤ p)
    (hgeom : ∀ a : A, nativeSupDist (toNativeSite (flag a).val) (root a) ≤ r) :
    Fintype.card A ≤ p*(2*r+1)^4*(Finset.univ.image flag).card := by
  classical
  let B := Finset.univ.image flag
  let g : A → B := fun a => ⟨flag a,Finset.mem_image.mpr ⟨a,Finset.mem_univ _,rfl⟩⟩
  have hc (x : B) : Fintype.card {a : A // g a=x} ≤ p*(2*r+1)^4 := by
    let e : {a : A // g a=x} → {a : A // flag a=x.val} :=
      fun a => ⟨a.val,congrArg Subtype.val a.property⟩
    have he : Function.Injective e := by
      intro a b h
      exact Subtype.ext (congrArg Subtype.val h)
    exact (Fintype.card_le_of_injective e he).trans
      (actualOldFailedMarkFiberBound432 D root flag r p hroot hgeom x.val)
  calc
    _ = Fintype.card (Σ x : B, {a : A // g a=x}) :=
      (Fintype.card_congr (Equiv.sigmaFiberEquiv g)).symm
    _ = ∑ x : B, Fintype.card {a : A // g a=x} := Fintype.card_sigma
    _ ≤ ∑ _x : B, p*(2*r+1)^4 := Finset.sum_le_sum (fun x _ => hc x)
    _ = _ := by simp [B,mul_comm]

theorem actualOldPlaquetteCornerCard432 (q : OldPlaquetteIndex n) :
    (actualOldPlaquetteCorners432 q).card ≤ 4 := by
  classical
  unfold actualOldPlaquetteCorners432
  have h1 := Finset.card_insert_le q.1
    ({advance q.1 q.2.1,advance q.1 q.2.2,advance (advance q.1 q.2.1) q.2.2} :
      Finset (XuGap.ActualFiniteSU2OverlapU01.Site n))
  have h2 := Finset.card_insert_le (advance q.1 q.2.1)
    ({advance q.1 q.2.2,advance (advance q.1 q.2.1) q.2.2} :
      Finset (XuGap.ActualFiniteSU2OverlapU01.Site n))
  have h3 := Finset.card_insert_le (advance q.1 q.2.2)
    ({advance (advance q.1 q.2.1) q.2.2} :
      Finset (XuGap.ActualFiniteSU2OverlapU01.Site n))
  simp only [Finset.card_singleton] at h3
  omega

/-- Every actual selected flag-site witness belongs to its
actual selected failed positive plaquette. Counting true distinct
plaquettes, each has at most four incident flags; no duplicate
energy charge when many marks use the same plaquette. -/
theorem actualOldSelectedFlagPlaquetteBound432
    (flag : A → OldOriginalFlag432 D) (badP : A → OldPlaquetteIndex n)
    (hcorner : ∀ a, (flag a).val ∈ actualOldPlaquetteCorners432 (badP a)) :
    (Finset.univ.image flag).card ≤ 4*(Finset.univ.image badP).card := by
  classical
  let s := Finset.univ.image flag
  let P := Finset.univ.image badP
  let e : OldOriginalFlag432 D ↪ XuGap.ActualFiniteSU2OverlapU01.Site n :=
    ⟨Subtype.val,Subtype.val_injective⟩
  have hs : s.map e ⊆ P.biUnion actualOldPlaquetteCorners432 := by
    intro v hv
    obtain ⟨f,hf,rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨a,ha,hfa⟩ := Finset.mem_image.mp hf
    exact Finset.mem_biUnion.mpr ⟨badP a,Finset.mem_image.mpr ⟨a,ha,rfl⟩,
      by rw [←hfa]; exact hcorner a⟩
  calc
    _ = (s.map e).card := (Finset.card_map e).symm
    _ ≤ (P.biUnion actualOldPlaquetteCorners432).card := Finset.card_le_card hs
    _ ≤ ∑ q∈P,(actualOldPlaquetteCorners432 q).card := Finset.card_biUnion_le
    _ ≤ ∑ _q∈P,4 := Finset.sum_le_sum (fun q _ => actualOldPlaquetteCornerCard432 q)
    _ = _ := by simp [P,mul_comm]

/-- This is the exact per-component raw failure count required
when converting its marked amplitude loss to distinct true
positive fine-seed cost. The caller retains the actual failed
p-membership/guard and owner joins in the preceding source. -/
theorem actualOldSelectedFailedCountByPlaquette432
    (root : A → NativeSite n) (flag : A → OldOriginalFlag432 D)
    (badP : A → OldPlaquetteIndex n) (r p : ℕ)
    (hroot : ∀ x : NativeSite n, Fintype.card {a : A // root a=x} ≤ p)
    (hgeom : ∀ a : A, nativeSupDist (toNativeSite (flag a).val) (root a) ≤ r)
    (hcorner : ∀ a, (flag a).val ∈ actualOldPlaquetteCorners432 (badP a)) :
    Fintype.card A ≤ 4*p*(2*r+1)^4*(Finset.univ.image badP).card := by
  classical
  calc
    _ ≤ p*(2*r+1)^4*(Finset.univ.image flag).card :=
      actualOldSelectedFailedMarkCount432 D root flag r p hroot hgeom
    _ ≤ p*(2*r+1)^4*(4*(Finset.univ.image badP).card) :=
      Nat.mul_le_mul_left _ (actualOldSelectedFlagPlaquetteBound432 D flag badP hcorner)
    _ = _ := by ring

/-- True raw failed positive p cannot have nonzero default factor
on an actual surviving original chosen fine-seed sector. This
is the exact actual(10.10) threshold, not an assumed extra seed. -/
theorem actualOldFailedPlaquetteMandatory432
    (t δ : ℝ) (ht : 0<t) (hδ : 0<δ) (hδt : 2*δ≤1)
    (U : Config n) (Sf : Finset (OldPlaquetteIndex n))
    (χ : ℝ → ℝ) (hχ : ∀ z,4≤z→χ z=0)
    (hdefault : ∀ q : OldPlaquetteIndex n,q.2.1<q.2.2→q∉Sf→
      XuGap.ActualChosenSeedSector851.smallProfile χ (δ*t)
        (Real.sqrt (actualChordSquared (plaquette U q.1 q.2.1 q.2.2))) ≠ 0)
    (q : OldPlaquetteIndex n) (hq : q∈actualOldStartupFailed432 t U) :
    q∈Sf := by
  by_contra hn
  have hq' := (Finset.mem_filter.mp hq).2
  exact (hdefault q hq'.1 hn)
    (XuGap.ActualChosenSeedSector851.actualStrongMandatory χ δ t _
      hδ ht hδt hχ hq'.2)

/-- Selected mark's already recorded failed p lies in the SAME
actual nondefault fine-seed subset. Multiplicity is thus paid
by the original actual distinct seed energy, not a new label. -/
theorem actualOldSelectedFailedCountBySeed432
    (root : A → NativeSite n) (flag : A → OldOriginalFlag432 D)
    (badP : A → OldPlaquetteIndex n) (r p : ℕ)
    (hroot : ∀ x : NativeSite n, Fintype.card {a : A // root a=x} ≤ p)
    (hgeom : ∀ a : A, nativeSupDist (toNativeSite (flag a).val) (root a) ≤ r)
    (hcorner : ∀ a, (flag a).val ∈ actualOldPlaquetteCorners432 (badP a))
    (t δ : ℝ) (ht : 0<t) (hδ : 0<δ) (hδt : 2*δ≤1)
    (U : Config n) (Sf : Finset (OldPlaquetteIndex n))
    (χ : ℝ → ℝ) (hχ : ∀ z,4≤z→χ z=0)
    (hdefault : ∀ q : OldPlaquetteIndex n,q.2.1<q.2.2→q∉Sf→
      XuGap.ActualChosenSeedSector851.smallProfile χ (δ*t)
        (Real.sqrt (actualChordSquared (plaquette U q.1 q.2.1 q.2.2))) ≠ 0)
    (hbad : ∀ a, badP a ∈ actualOldStartupFailed432 t U) :
    Fintype.card A ≤ 4*p*(2*r+1)^4*Sf.card := by
  classical
  have hsub : Finset.univ.image badP ⊆ Sf := by
    intro q hq
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hq
    exact actualOldFailedPlaquetteMandatory432 t δ ht hδ hδt U Sf χ hχ hdefault
      (badP a) (hbad a)
  exact (actualOldSelectedFailedCountByPlaquette432 D root flag badP r p
    hroot hgeom hcorner).trans
      (Nat.mul_le_mul_left _ (Finset.card_le_card hsub))

end
end Step17Source.Occupied.Marked
#print axioms Step17Source.Occupied.Marked.actualOldFailedMarkFiberBound432

#print axioms Step17Source.Occupied.Marked.actualOldOneGroupRootCard432
#print axioms Step17Source.Occupied.Marked.actualOldSelectedFailedMarkCount432

#print axioms Step17Source.Occupied.Marked.actualOldSelectedFlagPlaquetteBound432

#print axioms Step17Source.Occupied.Marked.actualOldSelectedFailedCountByPlaquette432

#print axioms Step17Source.Occupied.Marked.actualOldSelectedFailedCountBySeed432
