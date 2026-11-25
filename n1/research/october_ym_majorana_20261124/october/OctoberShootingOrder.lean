-- SPDX-License-Identifier: Apache-2.0
import YM.FullVolume.Finale.Program

set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.RG YM.FullVolume YM.FullVolume.Final YM.PhysicalNext.Repeat
open YM.PhysicalNext.Repeat.Legato Set
open scoped Topology

/-- On the retained Wilson shooting arc, reading the coarse inverse coupling
    gives an order isomorphism onto the entire nearby interval. Its inverse
    is the successful bare coupling among all trials of the original recipe. -/
theorem bare_shooting_order {G : Gauge} {R : Run G} {T : Campaign R}
    (winter : T.Winter) {p N : ℕ} (Y : Arc T.L.tunes p N 0) :
    ∃ e : Icc Y.left Y.right ≃o nearby R.alloy.B.a,
      (∀ x, (e x : ℝ) = (Y.replay x 0).beta) ∧
      ∀ (b : nearby R.alloy.B.a) (r : ℝ), successful T p N b r ↔ r = (e.symm b : ℝ) := by
  let f (x : ℝ) := (Y.replay x 0).beta
  have cont : ContinuousOn f (Icc Y.left Y.right) := (Y.priced 0 le_rfl (Nat.zero_le _)).beta
  have lo : f Y.left = low R.alloy.B.a 0 := Y.lower
  have hi : f Y.right = high R.alloy.B.a 0 := Y.upper
  have order := (fits (a:=R.alloy.B.a) T.gains.SimpleR 0).1
  have lowerMem : Y.left ∈ Icc Y.left Y.right := left_mem_Icc.mpr Y.nonempty
  have upperMem : Y.right ∈ Icc Y.left Y.right := right_mem_Icc.mpr Y.nonempty
  have shot (x : ℝ) (hx : x ∈ Icc Y.left Y.right) : successful T p N (f x) x :=
    ⟨Y.replay x,Y.trials x hx,rfl,Y.top x hx⟩
  have unique {b x y : ℝ} (hb : b ∈ nearby R.alloy.B.a)
      (hx : successful T p N b x) (hy : successful T p N b y) : x = y := by
    obtain ⟨u,hu,ub,ux⟩ := hx
    obtain ⟨v,hv,vb,vy⟩ := hy
    let U : Muse.Contest N p T.L := ⟨u,hu,ub.symm ▸ hb⟩
    let V : Muse.Contest N p T.L := ⟨v,hv,vb.symm ▸ hb⟩
    have eqn := winter.unique p N U V (ub.trans vb.symm) N le_rfl
    exact ux.symm.trans ((congrArg RG.Rep.beta eqn).trans vy)
  have within (x : ℝ) (hx : x ∈ Icc Y.left Y.right) : f x ∈ nearby R.alloy.B.a := by
    constructor
    · by_contra! bad
      obtain ⟨z,hz,eqn⟩ := intermediate_value_Icc hx.2
        (cont.mono (Icc_subset_Icc_left hx.1)) (show low R.alloy.B.a 0 ∈ Icc (f x) (f Y.right) from
          ⟨bad.le,hi.symm ▸ order⟩)
      have same := unique (left_mem_Icc.mpr order)
        (eqn ▸ shot z (Icc_subset_Icc_left hx.1 hz)) (lo ▸ shot Y.left lowerMem)
      have xl := le_antisymm (hz.1.trans_eq same) hx.1
      exact bad.ne (xl ▸ lo)
    · by_contra! bad
      obtain ⟨z,hz,eqn⟩ := intermediate_value_Icc hx.1
        (cont.mono (Icc_subset_Icc_right hx.2)) (show high R.alloy.B.a 0 ∈ Icc (f Y.left) (f x) from
          ⟨lo.symm ▸ order,bad.le⟩)
      have same := unique (right_mem_Icc.mpr order)
        (eqn ▸ shot z (Icc_subset_Icc_right hx.2 hz)) (hi ▸ shot Y.right upperMem)
      have xr := le_antisymm hx.2 (same ▸ hz.2)
      exact bad.ne' (xr ▸ hi)
  let F (x : Icc Y.left Y.right) : nearby R.alloy.B.a := ⟨f x,within x x.property⟩
  have strict : StrictMono F := by
    intro x y less
    change f x < f y
    by_contra! bad
    obtain ⟨z,hz,eqn⟩ := intermediate_value_Icc x.property.1
      (cont.mono (Icc_subset_Icc_right x.property.2))
      (show f y ∈ Icc (f Y.left) (f x) from ⟨lo.symm ▸ (within y y.property).1,bad⟩)
    have same := unique (within y y.property)
      (eqn ▸ shot z (Icc_subset_Icc_right x.property.2 hz)) (shot y y.property)
    exact (not_le_of_gt less) (show (y:ℝ) ≤ x from same ▸ hz.2)
  have onto (b : nearby R.alloy.B.a) : ∃ x, F x = b := by
    obtain ⟨x,hx,eqn⟩ := Y.covers b.property
    exact ⟨⟨x,hx⟩,Subtype.ext eqn⟩
  let e := strict.orderIsoOfRightInverse F (fun b => (onto b).choose) (fun b => (onto b).choose_spec)
  have value (x : Icc Y.left Y.right) : (e x : ℝ) = f x := rfl
  refine ⟨e,value,?_⟩
  intro b r
  have hits : f (e.symm b) = b := (value (e.symm b)).symm.trans (congrArg Subtype.val (e.apply_symm_apply b))
  have inverse := hits ▸ shot (e.symm b) (e.symm b).property
  exact ⟨fun h => unique b.property h inverse,fun h => h ▸ inverse⟩

end OctoberRecovery
#print axioms OctoberRecovery.bare_shooting_order
