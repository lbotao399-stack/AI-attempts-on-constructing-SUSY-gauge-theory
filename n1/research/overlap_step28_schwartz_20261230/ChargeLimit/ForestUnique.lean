import ChargeLimit.ForestWalk

/-! A global section of the relative gauge action, with uniqueness of the rooted transporter. -/
noncomputable section
open Paper
namespace ChargeLimit.Forest
open Whitney (Bit root node lo hi lo_self hi_self lo_ne hi_ne)
variable {N : ℕ+} {i j k : Fin 4} {x : Lattice N} {b d : Bit}

variable {G : Type} [Group G]
variable {U V : Links (N*2) G} {t s : Paper.Lattice (N*2) → G}

lemma path_unique (ht : Anchored t) (hf : Fixed (gauge t U)) (x : Lattice N) (b : Bit) :
    t (node x b) = walk U x b := by
  by_cases hb : b = root
  · rw [hb,Whitney.at_root,ht,walk_root]
  have hp := top_branch hb
  have h := hf x _ _ hp
  simp only [gauge,Whitney.step_lo x hp.low,hi_lo (top_on hb)] at h
  rw [walk,dif_neg hb,← path_unique ht hf x (lo b (top b hb))]
  exact (mul_inv_eq_one.mp h).symm
termination_by (active b).card
decreasing_by exact smaller hb

theorem unique (ht : Anchored t) (hf : Fixed (gauge t U)) : t = lift U := by
  funext y
  obtain ⟨⟨x,b⟩,rfl⟩ := (Whitney.cells N).surjective y
  rw [Whitney.cells_apply,lift_node,path_unique ht hf]

theorem section_exists (U : Links (N*2) G) :
    ∃! t, Anchored t ∧ Fixed (gauge t U) :=
  ⟨lift U,⟨anchor U,fixed U⟩,fun _ h => unique h.1 h.2⟩

theorem Fixed.lift_one (h : Fixed U) : lift U = 1 :=
  (unique (t:=1) (fun _ => rfl) (by rw [gauge_one]; exact h)).symm

theorem Fixed.reduce_eq (h : Fixed U) : reduce U = U := by
  rw [reduce,h.lift_one,gauge_one]

lemma lift_gauge (h : Anchored t) (U : Links (N*2) G) :
    lift (gauge t U) * t = lift U :=
  unique ((anchor _).mul h) (by rw [← gauge_mul]; exact fixed _)

theorem invariant (h : Anchored t) (U : Links (N*2) G) :
    reduce (gauge t U) = reduce U := by
  rw [reduce,gauge_mul,lift_gauge h]
  rfl

theorem orbit : reduce U = reduce V ↔ ∃ t, Anchored t ∧ gauge t U = V := by
  constructor
  · intro e
    refine ⟨(lift V)⁻¹ * lift U,(anchor V).inv.mul (anchor U),?_⟩
    rw [← gauge_mul,← reduce,e,reduce,gauge_mul,inv_mul_cancel,gauge_one]
  rintro ⟨t,h,rfl⟩
  exact (invariant h U).symm

end ChargeLimit.Forest
