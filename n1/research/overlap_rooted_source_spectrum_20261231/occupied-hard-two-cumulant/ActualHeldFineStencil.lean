import ActualHardTwoMarks

/-! Exact actual primitive fine read of each F_f λ marker on the
hard-two fiber. All four genuinely oriented forward plaquette links
are held R coordinates. No assertion of independence of the Wilson
conditional law or of the full forest support. -/
set_option maxHeartbeats 1200000
namespace Step17Source.Occupied.HardTwo
noncomputable section
open Matrix Complex MeasureTheory
open scoped Matrix BigOperators
open Classical

variable (N : ℕ+)

def parityMap : ZMod (N*2:ℕ+).val →+* ZMod 2 :=
  ZMod.castHom (by change 2∣N.val*2; exact dvd_mul_left 2 N.val) (ZMod 2)

theorem fineSite_parity (x : Paper.Lattice N) (i : Fin 4) :
    parityMap N (Paper.fineSite x i)=1 := by
  unfold Paper.fineSite
  rw [map_natCast]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_one,Nat.cast_ofNat]
  rw [show (2:ZMod 2)=0 by decide,zero_mul,zero_add]

def transverseLink (x : Paper.Lattice N) (ρ σ : Fin 4) : FineLink N :=
  (Paper.fineSite x+Paper.unitStep ρ,σ)

/-- A transverse link at the +ρ displaced odd site, in direction σ≠ρ,
still has odd σ coordinate. It is NOT a selected second link, even at
the seam and N=1. -/
theorem transverse_not_second (x : Paper.Lattice N) (ρ σ : Fin 4) (h : ρ≠σ)
    (e : CoarseLink N) : transverseLink N x ρ σ ≠ secondLink N e := by
  rcases e with ⟨y,μ⟩
  intro he
  have hμ : σ=μ := congrArg Prod.snd he
  subst μ
  have he' := congrFun (congrArg Prod.fst he) σ
  change Paper.fineSite x σ+Paper.unitStep (N:=N*2) ρ σ =
    Paper.fineSite y σ+Paper.unitStep (N:=N*2) σ σ at he'
  have hf := congrArg (parityMap N) he'
  rw [map_add,map_add,fineSite_parity N,fineSite_parity N] at hf
  simp only [Paper.unitStep,Pi.single_apply,if_neg (Ne.symm h),map_zero] at hf
  norm_num at hf
  exact (by decide : (1:ZMod 2)≠2) hf

def transverseHeld (x : Paper.Lattice N) (ρ σ : Fin 4) (h : ρ≠σ) : RIndex N :=
  ⟨transverseLink N x ρ σ, by
    rintro ⟨e,he⟩
    exact transverse_not_second N x ρ σ h e he.symm⟩

/-- The literal diagonal field strength is zero. This is not a
statement about distinct oriented forward faces. -/
theorem actual_fieldStrength_diagonal (U : Paper.GaugeField (N*2))
    (x : Paper.Lattice N) (ρ : Fin 4) (col : Fin 3) :
    Paper.fieldStrength U x ρ ρ col=0 := by
  unfold Paper.fieldStrength Paper.plaquette
  rw [mul_inv_cancel]
  change trace (Paper.pauli col * 1)/(2*I)=0
  rw [mul_one]
  have ht : trace (Paper.pauli col)=0 := by
    fin_cases col <;> simp [Paper.pauli,trace_fin_two]
  rw [ht,zero_div]

/-- The actual four R indices of an oriented forward plaquette. No
additional literal z-coordinate from a determining window is counted. -/
def faceRRead (x : Paper.Lattice N) (ρ σ : Fin 4) (h : ρ≠σ) : Finset (RIndex N) :=
  {heldFirst N (x,ρ),transverseHeld N x ρ σ h,
    heldFirst N (x,σ),transverseHeld N x σ ρ h.symm}

theorem faceRRead_card (x : Paper.Lattice N) (ρ σ : Fin 4) (h : ρ≠σ) :
    (faceRRead N x ρ σ h).card≤4 := by
  unfold faceRRead
  calc
    _ ≤ _+1 := Finset.card_insert_le _ _
    _ ≤ _+1+1 := Nat.add_le_add_right (Finset.card_insert_le _ _) _
    _ ≤ _+1+1+1 := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le _ _) _) _
    _ = 4 := by simp

/-- Physical ordered plaquette U_{xρ}U_{x+ρ,σ}
   (U_{xσ}U_{x+σ,ρ})^{-1}, no reordering of the noncommuting link factors. -/
def heldFace (x : Paper.Lattice N) (ρ σ : Fin 4) (h : ρ≠σ)
    (R : RField N) : Paper.SU2 :=
  R (heldFirst N (x,ρ))*R (transverseHeld N x ρ σ h)*
    (R (heldFirst N (x,σ))*R (transverseHeld N x σ ρ h.symm))⁻¹

theorem actual_fineFace_held (x : Paper.Lattice N) (ρ σ : Fin 4) (h : ρ≠σ)
    (R : RField N) (V : Paper.GaugeField N) :
    Paper.plaquette (restore N R V) (Paper.fineSite x) ρ σ=heldFace N x ρ σ h R := by
  unfold Paper.plaquette heldFace
  change restore N R V (heldFirst N (x,ρ)).val *
    restore N R V (transverseHeld N x ρ σ h).val *
      (restore N R V (heldFirst N (x,σ)).val *
        restore N R V (transverseHeld N x σ ρ h.symm).val)⁻¹ = _
  simp only [restore,hardTwo_inverse_held]

def heldGaugeFactor (m : RawPhysicalMark N) (R : RField N) : ℂ :=
  match m with
  | .bilinear _ _=>1
  | .strength x ρ σ _ col =>
    if h : ρ≠σ then trace (Paper.pauli col * (heldFace N x ρ σ h R).val)/(2*I)
    else 0

theorem actual_heldGaugeFactor (m : RawPhysicalMark N) (R : RField N) (V : Paper.GaugeField N) :
    markGaugeFactor N m (restore N R V)=heldGaugeFactor N m R := by
  cases m with
  | bilinear x u=>rfl
  | strength x ρ σ α col=>
    simp only [markGaugeFactor,heldGaugeFactor]
    split_ifs with h
    · unfold Paper.fieldStrength
      rw [actual_fineFace_held N x ρ σ h R V]
    · have he:ρ=σ := Classical.not_not.mp h
      subst σ
      exact actual_fieldStrength_diagonal N _ _ _ _

def markRRead (m : RawPhysicalMark N) : Finset (RIndex N) :=
  match m with
  | .bilinear _ _=>∅
  | .strength x ρ σ _ _=>if h : ρ≠σ then faceRRead N x ρ σ h else ∅

theorem markRRead_card (m : RawPhysicalMark N) : (markRRead N m).card≤4 := by
  cases m with
  | bilinear x u=>simp [markRRead]
  | strength x ρ σ α col=>
    simp only [markRRead]
    split_ifs with h
    · exact faceRRead_card N x ρ σ h
    · simp

/-- The gauge factor of every actual mark depends on precisely the
specified literal read support. The full Wilson conditional density
is NOT localized by this theorem. -/
theorem heldGaugeFactor_agree (m : RawPhysicalMark N) (R S : RField N)
    (h : ∀ e∈markRRead N m,R e=S e) :
    heldGaugeFactor N m R=heldGaugeFactor N m S := by
  cases m with
  | bilinear x u=>rfl
  | strength x ρ σ α col=>
    by_cases hn:ρ≠σ
    · simp only [heldGaugeFactor,dif_pos hn,markRRead] at h ⊢
      unfold heldFace
      have h1 := h (heldFirst N (x,ρ)) (by simp [faceRRead])
      have h2 := h (transverseHeld N x ρ σ hn) (by simp [faceRRead])
      have h3 := h (heldFirst N (x,σ)) (by simp [faceRRead])
      have h4 := h (transverseHeld N x σ ρ hn.symm) (by simp [faceRRead])
      rw [h1,h2,h3,h4]
    · simp [heldGaugeFactor,hn]

def jointRRead (l : List (RawPhysicalMark N)) : Finset (RIndex N) :=
  l.foldr (fun m s=>markRRead N m ∪ s) ∅

def heldJointGaugeWord (l : List (RawPhysicalMark N)) (R : RField N) : ℂ :=
  (l.map (fun m=>heldGaugeFactor N m R)).prod

theorem jointRRead_card (l : List (RawPhysicalMark N)) :
    (jointRRead N l).card≤4*l.length := by
  induction l with
  | nil=>simp [jointRRead]
  | cons m l ih=>
    change (markRRead N m ∪ jointRRead N l).card≤4*(l.length+1)
    have h := Finset.card_union_le (markRRead N m) (jointRRead N l)
    have hm := markRRead_card N m
    omega

theorem actual_heldJointGaugeWord (l : List (RawPhysicalMark N))
    (R : RField N) (V : Paper.GaugeField N) :
    jointGaugeWord N l (restore N R V)=heldJointGaugeWord N l R := by
  unfold jointGaugeWord heldJointGaugeWord
  congr 1
  apply List.map_congr_left
  intro m _
  exact actual_heldGaugeFactor N m R V

theorem heldJointGaugeWord_agree (l : List (RawPhysicalMark N)) (R S : RField N)
    (h : ∀ e∈jointRRead N l,R e=S e) :
    heldJointGaugeWord N l R=heldJointGaugeWord N l S := by
  induction l with
  | nil=>rfl
  | cons m l ih=>
    change heldGaugeFactor N m R*heldJointGaugeWord N l R =
      heldGaugeFactor N m S*heldJointGaugeWord N l S
    have h' : ∀ e∈markRRead N m ∪ jointRRead N l,R e=S e := h
    have hm := heldGaugeFactor_agree N m R S (fun e he=>h' e (Finset.mem_union_left _ he))
    have hl := ih (fun e he=>h' e (Finset.mem_union_right _ he))
    rw [hm,hl]

/-- Actual undivided joint gauge coefficient written on its literal
held R stencil. q no longer explicitly depends on V in coordinates,
but the COMPLETE Wilson weight still depends on V and all R. -/
theorem fineGaugeCoefficient_held_stencil (β : ℝ) (c : Paper.SU2→ℝ)
    (l : List (RawPhysicalMark N)) (V : Paper.GaugeField N) :
    fineGaugeCoefficient N β c (jointGaugeWord N l) V =
      ∫ R,(Paper.wilsonWeight β c (restore N R V):ℂ)*heldJointGaugeWord N l R
        ∂rMeasure N := by
  unfold fineGaugeCoefficient
  simp_rw [actual_heldJointGaugeWord]

end
end Step17Source.Occupied.HardTwo

#print axioms Step17Source.Occupied.HardTwo.fineSite_parity
#print axioms Step17Source.Occupied.HardTwo.transverse_not_second
#print axioms Step17Source.Occupied.HardTwo.actual_fieldStrength_diagonal
#print axioms Step17Source.Occupied.HardTwo.faceRRead_card
#print axioms Step17Source.Occupied.HardTwo.actual_fineFace_held
#print axioms Step17Source.Occupied.HardTwo.actual_heldGaugeFactor
#print axioms Step17Source.Occupied.HardTwo.markRRead_card
#print axioms Step17Source.Occupied.HardTwo.heldGaugeFactor_agree
#print axioms Step17Source.Occupied.HardTwo.jointRRead_card
#print axioms Step17Source.Occupied.HardTwo.actual_heldJointGaugeWord
#print axioms Step17Source.Occupied.HardTwo.heldJointGaugeWord_agree
#print axioms Step17Source.Occupied.HardTwo.fineGaugeCoefficient_held_stencil
