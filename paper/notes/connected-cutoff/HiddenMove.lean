import HiddenFaces
import HiddenPrice

/-! # Disjoint single-link moves and the smooth Wilson density -/

namespace Paper.Occupied
open ConnectedCutoff MeasureTheory
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {N : ℕ+} {t β : ℝ} {w : SU2 → ℝ}

def hiddenMove (x : Lattice N) (g : SU2) (U : GaugeField (N*2)) : GaugeField (N*2) :=
  fun e => (if e = hiddenLink x then g else 1) * U e

theorem hiddenMove_preserving (x : Lattice N) (g : SU2) :
    MeasurePreserving (hiddenMove x g) (gaugeMeasure (N*2)) (gaugeMeasure (N*2)) := by
  unfold hiddenMove gaugeMeasure
  exact measurePreserving_pi (fun _ : Lattice (N*2) × Fin 4 => haar) (fun _ => haar)
    fun _ => measurePreserving_mul_left haar _

variable {x z : Lattice N} {g : SU2} {U : GaugeField (N*2)}

theorem hiddenMove_else (e) (he : e ≠ hiddenLink x) : hiddenMove x g U e = U e := by
  simp [hiddenMove,he]

def hiddenEvent (x : Lattice N) (t : ℝ) : Set (GaugeField (N*2)) :=
  {U | ∀ p ∈ hiddenFaces x, size (plaquette U p.1 p.2.1 p.2.2) ≤ t}

theorem hiddenEvent_closed (x : Lattice N) (t : ℝ) : IsClosed (hiddenEvent x t) := by
  simp only [hiddenEvent,Set.setOf_forall]
  refine isClosed_iInter fun p => isClosed_iInter fun _ => ?_
  exact isClosed_le ((continuous_subtype_val.comp
    (plaquette_continuous _ _ _)).sub continuous_const).norm continuous_const

theorem hiddenFaces_order {e : Lattice (N*2) × Fin 4 × Fin 4} (he : e ∈ hiddenFaces x) :
    e.2.1 < e.2.2 := ((mem_hiddenFaces_iff_edges x _ _ _).mp he).1

theorem hiddenEvent_collar (x : Lattice N) : collar N t ⊆ hiddenEvent x t :=
  fun _ h p hp => h p (hiddenFaces_order hp)

theorem hiddenEvent_other (hne : x ≠ z) :
    hiddenMove x g U ∈ hiddenEvent z t ↔ U ∈ hiddenEvent z t := by
  have h (p) (hp : p ∈ hiddenFaces z) :
      plaquette (hiddenMove x g U) p.1 p.2.1 p.2.2 = plaquette U p.1 p.2.1 p.2.2 :=
    hiddenFaces_plaquette_congr (hiddenFaces_order hp)
      (fun h => hne (hiddenFaces_unique h hp)) hiddenMove_else
  exact ⟨fun hu p hp => (h p hp) ▸ hu p hp, fun hu p hp => (h p hp).symm ▸ hu p hp⟩

theorem hiddenMove_bounds (hg : size g = 3*t) (hu : U ∈ hiddenEvent x t)
    (p) (hp : p ∈ hiddenFaces x) :
    2*t ≤ size (plaquette (hiddenMove x g U) p.1 p.2.1 p.2.2) ∧
    size (plaquette (hiddenMove x g U) p.1 p.2.1 p.2.2) ≤ 4*t := by
  obtain ⟨y,i,j⟩ := p
  have hb := hu _ hp
  obtain ⟨rfl,hj,h⟩ := mem_hiddenFaces.mp hp
  have ne (v : Lattice (N*2)) : (v,j) ≠ hiddenLink x :=
    fun e => hj.ne' (congrArg Prod.snd e)
  simp only [plaquette,hiddenMove_else _ (ne _)] at hb ⊢
  rcases h with h | h
  · have hh : (y,0) = hiddenLink x := Prod.ext h rfl
    have hn : (y + unitStep j,0) ≠ hiddenLink x :=
      fun k => hiddenFaces_not_both x x y 0 j ⟨hh,k⟩
    rw [hiddenMove_else _ hn, show hiddenMove x g U (y,0) = g * U (y,0) by
      simp only [hiddenMove,if_pos hh]]
    exact hidden_size_left _ _ _ _ g hg hb
  · have hh : (y + unitStep j,0) = hiddenLink x := Prod.ext h rfl
    have hn : (y,0) ≠ hiddenLink x :=
      fun k => hiddenFaces_not_both x x y 0 j ⟨k,hh⟩
    rw [hiddenMove_else _ hn, show hiddenMove x g U (y + unitStep j,0) =
      g * U (y + unitStep j,0) by simp only [hiddenMove,if_pos hh]]
    have eq (C D : SU2) : C * (g * D) = ((C*g*C⁻¹)*C)*D := by group
    rw [eq]
    exact hidden_size_right _ _ _ _ _ ((size_conj g _).trans hg) hb

theorem hiddenEvent_exit (ht : 0 < t) (hg : size g = 3*t) (hu : U ∈ hiddenEvent x t) :
    hiddenMove x g U ∉ hiddenEvent x t := by
  intro hf
  have h := (hiddenMove_bounds hg hu _ (hiddenFaces_mem x)).1
  exact (show t < 2*t by linarith only [ht]).not_ge (h.trans (hf _ (hiddenFaces_mem x)))

/-- All other factors cancel pointwise even for zeros of the cutoff. -/
theorem hiddenMove_wilson (ht : 0 < t) (hβ : 0 ≤ β) (hw : IsCutoff w)
    (hl : ∀ a, size a ≤ 4*t → w 1/2 ≤ w a ∧ w a ≤ 2*w 1)
    (hg : size g = 3*t) (hu : U ∈ hiddenEvent x t) :
    ((1/4)*Real.exp (-8*β*t^2))^6 * wilsonWeight β w U ≤
      wilsonWeight β w (hiddenMove x g U) := by
  let r := (1/4)*Real.exp (-8*β*t^2)
  let f (V : GaugeField (N*2)) (p : Lattice (N*2) × Fin 4 × Fin 4) :=
    if p.2.1 < p.2.2 then hiddenWeight β w (plaquette V p.1 p.2.1 p.2.2) else 1
  have prod : r^6 = ∏ p, if p ∈ hiddenFaces x then r else 1 := by
    rw [← Finset.prod_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
      Finset.prod_const,hiddenFaces_card_eq]
  change r^6 * (∏ p, f U p) ≤ ∏ p, f (hiddenMove x g U) p
  rw [prod,← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod
  · intro p _
    have hn : 0 ≤ f U p := by
      unfold f hiddenWeight
      split_ifs
      · exact mul_nonneg (Real.exp_pos _).le (hw.nonneg _)
      · exact zero_le_one
    exact mul_nonneg (by unfold r; split_ifs <;> positivity) hn
  · intro p _
    by_cases hp : p ∈ hiddenFaces x
    · have hij := hiddenFaces_order hp
      simp only [f,if_pos hp,if_pos hij]
      exact hiddenWeight_le hβ hw.one hl ((hu p hp).trans (by linarith only [ht]))
        (hiddenMove_bounds hg hu p hp).2
    · rw [if_neg hp,one_mul]
      unfold f
      split_ifs with hij
      · rw [hiddenFaces_plaquette_congr hij hp (hiddenMove_else (x:=x) (g:=g) (U:=U))]
      · exact le_rfl

end
end Paper.Occupied
