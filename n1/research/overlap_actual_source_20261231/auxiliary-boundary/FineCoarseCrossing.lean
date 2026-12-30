import FineBoundaryTopology

/-! The actual hard-two fermion link of Paper.Functional, on the actual
odd-root fine chart. At a reflected-plane crossing its two positive-root
fine links occupy opposite slabs. Its adjoint color matrix splits across
a single common midpoint color index, with the right half transporter
read backwards. No use of the native identity-crossing gauge fix. -/
set_option autoImplicit false
noncomputable section
namespace Step18Aux.Boundary
open Paper Matrix
open scoped BigOperators

theorem fineSite_val {N : ℕ+} (x : Paper.Lattice N) (axis : Fin 4) :
    (fineSite x axis).val=2*(x axis).val+1 := by
  unfold fineSite
  rw [ZMod.val_natCast]
  apply Nat.mod_eq_of_lt
  have h := ZMod.val_lt (x axis)
  change 2*(x axis).val+1<N.val*2
  omega

/-- Internal cut: when the next fine vertex is the plane t=N,
the first directed fine half-link is plus and second is minus. -/
theorem crossing_midplane_tags {N : ℕ+} (x : Paper.Lattice N) (axis : Fin 4)
    (hcross : 2*(x axis).val+2=N.val) :
    linkTag axis (fineSite x,axis)=.plus ∧
    linkTag axis (fineSite x+unitStep (N:=N*2) axis,axis)=.minus := by
  rw [linkTag_normal (N:=N),linkTag_normal (N:=N),fineSite_val,
    val_shift_normal (N:=N),fineSite_val]
  have hN := N.pos
  have hn : 2*(x axis).val+1+1<N.val*2 := by omega
  rw [Nat.mod_eq_of_lt hn]
  have h0 : 2*(x axis).val+1<N.val := by omega
  have h1 : ¬2*(x axis).val+1+1<N.val := by omega
  simp [normalTag,h0,h1]

/-- Periodic cut: the other coarse crossing goes from fine 2N-1 to fine 0
to fine 1. Both planes are accounted for; no wraparound gap. -/
theorem crossing_wrap_tags {N : ℕ+} (x : Paper.Lattice N) (axis : Fin 4)
    (hcross : (x axis).val+1=N.val) :
    linkTag axis (fineSite x,axis)=.minus ∧
    linkTag axis (fineSite x+unitStep (N:=N*2) axis,axis)=.plus := by
  rw [linkTag_normal (N:=N),linkTag_normal (N:=N),fineSite_val,
    val_shift_normal (N:=N),fineSite_val]
  have hN := N.pos
  have he : 2*(x axis).val+1+1=N.val*2 := by omega
  rw [he,Nat.mod_self]
  have h0 : ¬2*(x axis).val+1<N.val := by omega
  simp [normalTag,h0,hN]

/-- Ordinary strictly interior coarse site, measured in the actual fine
coordinate. Its forward elementary field-strength plaquette lies in
its closed slab, including possible boundary tangential edges at t±1. -/
theorem interior_fieldStrength_tag_plus {N : ℕ+} (axis : Fin 4) (x : Paper.Lattice N)
    (ρ σ : Fin 4) (h : 0<2*(x axis).val+1 ∧ 2*(x axis).val+1<N.val) :
    faceTag axis (N:=N) (fineSite x,ρ,σ)=.plus := by
  unfold faceTag
  simp only [fineSite_val]
  split
  · simp [normalTag,h.2]
  · have h0 : 2*(x axis).val+1≠0 := by omega
    have h1 : 2*(x axis).val+1≠N.val := by omega
    simp [tangentTag,normalTag,h1,h.2]

theorem interior_fieldStrength_tag_minus {N : ℕ+} (axis : Fin 4) (x : Paper.Lattice N)
    (ρ σ : Fin 4) (h : N.val<2*(x axis).val+1) :
    faceTag axis (N:=N) (fineSite x,ρ,σ)=.minus := by
  unfold faceTag
  simp only [fineSite_val]
  have hn := N.pos
  have h0 : 2*(x axis).val+1≠0 := by omega
  have h1 : 2*(x axis).val+1≠N.val := by omega
  have hl : ¬2*(x axis).val+1<N.val := by omega
  split
  · simp [normalTag,hl]
  · simp [tangentTag,normalTag,h1,hl]

theorem actual_fieldStrength_local {N : ℕ+} (axis : Fin 4) (s : Slab)
    (x : Paper.Lattice N) (ρ σ : Fin 4) (a : Fin 3)
    (U V : GaugeField (N*2))
    (h : ∀ e,Allowed s (linkTag axis e) → U e=V e)
    (hρσ : ρ≠σ) (hs : faceTag axis (N:=N) (fineSite x,ρ,σ)=s) :
    fieldStrength U x ρ σ a=fieldStrength V x ρ σ a := by
  unfold fieldStrength
  have hp := plaquette_agree axis s U V h (fineSite x,ρ,σ) hρσ hs
  rw [hp]

theorem adjoint_inv_eq_star (g : SU2) : adjoint g⁻¹=star (adjoint g) := by
  have hu := Matrix.mem_unitaryGroup_iff'.mp (adjoint_unitary g)
  calc
    adjoint g⁻¹ = (star (adjoint g)*adjoint g)*adjoint g⁻¹ := by rw [hu,one_mul]
    _ = star (adjoint g)*(adjoint g*adjoint g⁻¹) := by rw [mul_assoc]
    _ = star (adjoint g) := by rw [← adjoint_mul,mul_inv_cancel,adjoint_one,mul_one]

def forwardColor {N : ℕ+} (U : GaugeField (N*2)) (x : Paper.Lattice N) (axis : Fin 4)
    (i c : Fin 3) : ℂ := adjoint (U (fineSite x,axis)) i c

def backwardColor {N : ℕ+} (U : GaugeField (N*2)) (x : Paper.Lattice N) (axis : Fin 4)
    (j c : Fin 3) : ℂ := adjoint (U (fineSite x+unitStep axis,axis))⁻¹ j c

/-- Exact single shared color basis on the common midpoint. This is the
literal hard-two transport; the two half vector entries can differ.
It is not assuming that the coarse crossing transporter is identity. -/
theorem fermion_cross_color {N : ℕ+} (U : GaugeField (N*2)) (x : Paper.Lattice N) (axis : Fin 4)
    (i j : Fin 3) :
    adjoint (fermionLinks U (x,axis)) i j =
      ∑ c,forwardColor U x axis i c * star (backwardColor U x axis j c) := by
  unfold fermionLinks forwardColor backwardColor
  rw [adjoint_mul,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro c _
  rw [adjoint_inv_eq_star,Matrix.star_apply,star_star]

/-- The two factors use only their literal fine half-links; in the internal
crossing the first is in the positive interior and the second negative. -/
theorem forwardColor_midplane_local {N : ℕ+} (x : Paper.Lattice N) (axis : Fin 4)
    (hcross : 2*(x axis).val+2=N.val) (U V : GaugeField (N*2))
    (h : ∀ e,Allowed .plus (linkTag axis e) → U e=V e) :
    forwardColor U x axis=forwardColor V x axis := by
  funext i c
  unfold forwardColor
  rw [h _ (Or.inr (crossing_midplane_tags x axis hcross).1)]

theorem backwardColor_midplane_local {N : ℕ+} (x : Paper.Lattice N) (axis : Fin 4)
    (hcross : 2*(x axis).val+2=N.val) (U V : GaugeField (N*2))
    (h : ∀ e,Allowed .minus (linkTag axis e) → U e=V e) :
    backwardColor U x axis=backwardColor V x axis := by
  funext j c
  unfold backwardColor
  rw [h _ (Or.inr (crossing_midplane_tags x axis hcross).2)]

theorem forwardColor_wrap_local {N : ℕ+} (x : Paper.Lattice N) (axis : Fin 4)
    (hcross : (x axis).val+1=N.val) (U V : GaugeField (N*2))
    (h : ∀ e,Allowed .minus (linkTag axis e) → U e=V e) :
    forwardColor U x axis=forwardColor V x axis := by
  funext i c
  unfold forwardColor
  rw [h _ (Or.inr (crossing_wrap_tags x axis hcross).1)]

theorem backwardColor_wrap_local {N : ℕ+} (x : Paper.Lattice N) (axis : Fin 4)
    (hcross : (x axis).val+1=N.val) (U V : GaugeField (N*2))
    (h : ∀ e,Allowed .plus (linkTag axis e) → U e=V e) :
    backwardColor U x axis=backwardColor V x axis := by
  funext j c
  unfold backwardColor
  rw [h _ (Or.inr (crossing_wrap_tags x axis hcross).2)]

#print axioms fineSite_val
#print axioms crossing_midplane_tags
#print axioms crossing_wrap_tags
#print axioms interior_fieldStrength_tag_plus
#print axioms interior_fieldStrength_tag_minus
#print axioms actual_fieldStrength_local
#print axioms adjoint_inv_eq_star
#print axioms fermion_cross_color
#print axioms forwardColor_midplane_local
#print axioms backwardColor_midplane_local
#print axioms forwardColor_wrap_local
#print axioms backwardColor_wrap_local
end Step18Aux.Boundary
