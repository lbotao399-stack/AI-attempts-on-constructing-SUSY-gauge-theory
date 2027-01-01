import B7ActualOldOriginalAPUniformLocality432

/-! Literal integer margin condition for the original physical site torus
implies exact nonwrapping Wilson path cone. No unspecified cone witness. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 XuGap.ActualU1WilsonFrameU01
open LatticeGap
variable {n:ℕ}[NeZero n]

def InteriorMargin (k:ℕ)(x:Site n):Prop:=
  ∀μ:Fin 4,k≤(coord x μ).val ∧ (coord x μ).val+k<n

theorem advance_coord_self (x:Site n)(μ:Fin 4):
    coord (advance x μ) μ=coord x μ+1:=by
  fin_cases μ <;> simp [advance,coord]

theorem advance_coord_val_nonwrap (x:Site n)(μ:Fin 4)(hn:1<n)
    (h:(coord x μ).val+1<n):
    (coord (advance x μ) μ).val=(coord x μ).val+1:=by
  rw [advance_coord_self,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt hn,Nat.mod_eq_of_lt h]

theorem predecessor_coord_val_nonwrap (x y:Site n)(μ:Fin 4)(hn:1<n)
    (h:advance y μ=x)(hx:0<(coord x μ).val):
    (coord y μ).val+1=(coord x μ).val:=by
  have he:(coord x μ).val=((coord y μ).val+1)%n:=by
    rw [←h,advance_coord_self,Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt hn]
  by_cases hy:(coord y μ).val+1<n
  · rw [Nat.mod_eq_of_lt hy] at he
    exact he.symm
  · have hj:(coord y μ).val<n:=(coord y μ).isLt
    have hz:(coord y μ).val+1=n:=by omega
    rw [hz,Nat.mod_self] at he
    omega

theorem margin_seamFree {k:ℕ}{x:Site n}(h:InteriorMargin (k+1) x):
    SeamFree x:=by
  intro μ
  have hx:=h μ
  have hn:1<n:=by omega
  constructor
  · omega
  · intro y hy
    have hp:=predecessor_coord_val_nonwrap x y μ hn hy (by omega)
    have hv: (coord x μ).val<n:=(coord x μ).isLt
    omega

theorem margin_neighbor {k:ℕ}{x y:Site n}(h:InteriorMargin (k+1) x)
    (hy:Near x y):InteriorMargin k y:=by
  intro ν
  have hx:=h ν
  have hn:1<n:=by omega
  rcases hy with he|⟨μ,he|he⟩
  · subst y
    omega
  · subst y
    by_cases hμ:μ=ν
    · subst μ
      rw [advance_coord_val_nonwrap x ν hn (by omega)]
      omega
    · rw [advance_coord_other x μ ν hμ]
      omega
  · by_cases hμ:μ=ν
    · subst μ
      have hp:=predecessor_coord_val_nonwrap x y ν hn he.symm (by omega)
      omega
    · have hp:coord x ν=coord y ν:=by rw [he,advance_coord_other y μ ν hμ]
      rw [←hp]
      omega

theorem margin_safeCone (k:ℕ)(x:Site n)(h:InteriorMargin k x):SafeCone k x:=by
  induction k generalizing x with
  | zero=>exact True.intro
  | succ k ih=>
    exact ⟨margin_seamFree h,fun y hy=>ih y (margin_neighbor h hy)⟩

theorem actual_AP_uniform_local_polarity_margin (U:Config n)(β:ℝ)(R:ℕ)(i j:Slot n)
    (hA:gaugeDensity β U≠0)(hP:Magnetic.gaugeDensity β U≠0)
    (h:InteriorMargin (2*R) i.1):
    ‖polarity (wilsonH U) i j-polarity (Magnetic.wilsonH U) i j‖≤1024*qBound^R:=
  actual_AP_uniform_local_polarity U β R i j hA hP (margin_safeCone _ _ h)

end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_AP_uniform_local_polarity_margin
