import ChargeLimit.Probe

/-! Removing the countability restriction at fixed radii. -/
noncomputable section
open Paper Filter
open scoped InnerProductSpace
namespace ChargeLimit.Physical.TestFamily
variable (B : TestFamily) {T : QuantumTheory} {W : IsWightman T} {z y w : ℂ}

theorem single {k : Fin 2 → Fin 2 → Fin 4 → ℂ}
    (h : ∀ p, B.Checks (kin W) z y w k p) : FiniteSingle (kin W) z y w := by
  intro n α b f hf u v _ _
  have hr : OperatorPath (singleAt T z y α n b) :=
    OperatorPath.action (regular_field W (.bilinear b))
      (current_adj (kin W) z y 3 (Fin.castAdd 2 α) (standard (innerIndex n))) 1
  have hc := isClosed_eq ((continuous_const (y:=(vec (kin W) u:T.H))).inner
      (𝕜:=ℂ) (hr (vec (kin W) v)).continuous)
    (continuous_variation W w α b (vec (kin W) u) (vec (kin W) v))
  refine closure_minimal ?_ hc (B.dense n hf)
  intro g hg
  obtain ⟨_,hd⟩ := (current_adj (kin W) z y 3 (Fin.castAdd 2 α)
    (standard (innerIndex n))).action (field_adj (kin W) (.bilinear b) g) 1
  obtain ⟨_,hv⟩ := varied_adjoint (kin W) w α b g
  have he : ∀ x d, ⟪(B.spectator (kin W) x:T.H),
      ((singleAt T z y α n b g - varied T w α b g) (B.spectator (kin W) d):T.H)⟫_ℂ = 0 := by
    intro x d
    rw [LinearMap.sub_apply,Submodule.coe_sub,inner_sub_right,varied_inner]
    exact sub_eq_zero.mpr ((h ⟨n,⟨g,hg⟩,x,d⟩).single α b)
  have hx := B.from_spectators W (E:=singleAt T z y α n b g - varied T w α b g)
    (hd.sub hv) he u v
  rw [LinearMap.sub_apply,Submodule.coe_sub,inner_sub_right,varied_inner] at hx
  exact sub_eq_zero.mp hx

theorem double (W : IsWightman T) (J K : Current T) (k : Fin 4 → ℂ)
    (h : ∀ p, B.pairTest (kin W) (J.J standard) (K.J standard) k p) :
    FiniteDouble (kin W) (J.J standard) (K.J standard) k := by
  intro n l f hf u v _ _
  have hr := regular_twice W J K n l (vec (kin W) v)
  have hc := isClosed_eq ((continuous_const (y:=(vec (kin W) u:T.H))).inner
    (𝕜:=ℂ) hr.continuous)
    (continuous_drift_slot W k l (vec (kin W) u) (vec (kin W) v))
  refine closure_minimal ?_ hc (B.dense n hf)
  intro g hg
  have ha := field_adj (kin W) l g
  obtain ⟨_,he⟩ := adj_twice (kin W) J K ha (sign (parity l)) (innerIndex n) (outerIndex n)
  exact B.drift_from_spectators W he ha k (fun x d => h ⟨n,⟨g,hg⟩,x,d⟩ l) u v

theorem of_all (D : WordDomain W) (hw : w ≠ 0) (ht : Cells.trace (kin W) z y = 0)
    (h : ∀ p, B.Pass (kin W) z y w p) : FiniteWard (kin W) z y w := by
  have hc := B.divergence (W:=W) h
  let c := (divergence_iff D).mp hc
  exact ⟨hw,hc,ht,B.single (W:=W) h,
    fun α β => B.double W (direct c α) (opposite (kin W) c β) _
      (fun p => (h p).mixed α β),
    fun α β => B.double W (direct c α) (direct c β) _ (fun p => (h p).zero α β)⟩

theorem on_words (D : WordDomain W) :
    WardData (kin W) z y w ↔
      w ≠ 0 ∧ Cells.trace (kin W) z y = 0 ∧ ∀ p, B.Pass (kin W) z y w p := by
  rw [← finite_ward_iff D]
  exact ⟨fun h => ⟨h.w_ne,h.trace,B.pass_of_finite h⟩,fun h => B.of_all D h.1 h.2.1 h.2.2⟩

end ChargeLimit.Physical.TestFamily
