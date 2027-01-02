import TraceStrip
import Paper.Wilson

/-! # Time reflection of the two-hop gluino lattice

On odd fine sites the reflection y₃ ↦ −y₃ induces x₃ ↦ −1−x₃.
A positive time edge becomes a negative edge. On the two-hop path this
reverses both the order of the two factors and their orientations.
-/
namespace Paper.Reflection
noncomputable section
variable {N : ℕ+}

def coarseMirror (x : Lattice N) : Lattice N :=
  fun i => if i = 3 then -1 - x i else x i

private def mirrorThroughZero (y : Lattice N) : Lattice N :=
  fun i => if i = 3 then -y i else y i

def fineMirror (y : Lattice (N*2)) : Lattice (N*2) :=
  fun i => if i = 3 then -y i else y i

def mirrorLinks (U : GaugeField N) : GaugeField N :=
  fun e => if e.2 = 3 then (U (coarseMirror (e.1 + unitStep e.2),e.2))⁻¹
    else U (coarseMirror e.1,e.2)

def mirrorFineLinks (U : GaugeField (N*2)) : GaugeField (N*2) :=
  fun e => if e.2 = 3 then (U (fineMirror (e.1 + unitStep e.2),e.2))⁻¹
    else U (fineMirror e.1,e.2)

@[simp] theorem coarseMirror_twice (x : Lattice N) : coarseMirror (coarseMirror x) = x := by
  funext i
  by_cases h : i = 3 <;> simp [coarseMirror,h]

@[simp] theorem fineMirror_twice (y : Lattice (N*2)) : fineMirror (fineMirror y) = y := by
  have aux (M : ℕ+) (z : Lattice M) : mirrorThroughZero (mirrorThroughZero z) = z := by
    funext i
    by_cases h : i = 3 <;> simp [mirrorThroughZero,h]
  exact aux _ y

theorem coarseMirror_step_time (x : Lattice N) :
    coarseMirror (x + unitStep 3) = coarseMirror x - unitStep 3 := by
  funext i
  by_cases h : i = 3 <;> simp [coarseMirror,unitStep,h]
  ring

theorem coarseMirror_step_space (x : Lattice N) {i : Fin 4} (hi : i ≠ 3) :
    coarseMirror (x + unitStep i) = coarseMirror x + unitStep i := by
  funext j
  by_cases h : j = 3 <;> simp [coarseMirror,unitStep,Pi.single_apply,h,Ne.symm hi]

theorem fineMirror_step_time (y : Lattice (N*2)) :
    fineMirror (y + unitStep 3) = fineMirror y - unitStep 3 := by
  have aux (M : ℕ+) (z : Lattice M) :
      mirrorThroughZero (z + unitStep 3) = mirrorThroughZero z - unitStep 3 := by
    funext i
    by_cases h : i = 3 <;> simp [mirrorThroughZero,unitStep,h,sub_eq_add_neg]
    exact add_comm _ _
  exact aux _ y

theorem fineMirror_step_space (y : Lattice (N*2)) {i : Fin 4} (hi : i ≠ 3) :
    fineMirror (y + unitStep i) = fineMirror y + unitStep i := by
  have aux (M : ℕ+) (z : Lattice M) :
      mirrorThroughZero (z + unitStep i) = mirrorThroughZero z + unitStep i := by
    funext j
    by_cases h : j = 3 <;> simp [mirrorThroughZero,unitStep,h,Ne.symm hi]
  exact aux _ y

@[simp] theorem mirrorLinks_twice (U : GaugeField N) : mirrorLinks (mirrorLinks U) = U := by
  funext ⟨x,i⟩
  by_cases hi : i = 3
  · subst i
    simp only [mirrorLinks,if_true,coarseMirror_step_time,sub_add_cancel,coarseMirror_twice,inv_inv]
  · simp only [mirrorLinks,if_neg hi,coarseMirror_twice]

@[simp] theorem mirrorFineLinks_twice (U : GaugeField (N*2)) :
    mirrorFineLinks (mirrorFineLinks U) = U := by
  funext ⟨y,i⟩
  by_cases hi : i = 3
  · subst i
    simp only [mirrorFineLinks,if_true,fineMirror_step_time,sub_add_cancel,fineMirror_twice,inv_inv]
  · simp only [mirrorFineLinks,if_neg hi,fineMirror_twice]

theorem coarseMirror_val (x : Lattice N) :
    (coarseMirror x 3).val = N.val - 1 - (x 3).val := by
  have hx := ZMod.val_lt (x 3)
  have hc : ((N.val - 1 - (x 3).val : ℕ) : ZMod N.val) = -1 - x 3 := by
    rw [Nat.cast_sub (by omega),Nat.cast_sub (by omega),ZMod.natCast_self,
      Nat.cast_one,ZMod.natCast_zmod_val,zero_sub]
  simp only [coarseMirror,if_true]
  rw [← hc,ZMod.val_natCast_of_lt (by omega)]

theorem fineSite_coarseMirror (x : Lattice N) :
    fineSite (coarseMirror x) = fineMirror (fineSite x) := by
  funext i
  by_cases h : i = 3
  · subst i
    have hx := ZMod.val_lt (x 3)
    have hs : 2*(N.val - 1 - (x 3).val)+1+(2*(x 3).val+1) = (N*2 : ℕ+).val := by
      change _ = N.val * 2
      omega
    simp only [fineSite,fineMirror,if_true,coarseMirror_val]
    rw [← add_eq_zero_iff_eq_neg,← Nat.cast_add,hs,ZMod.natCast_self]
  · simp [fineSite,fineMirror,coarseMirror,h]

/-- Reflection commutes exactly with the prescribed two-link blocking. -/
theorem fermionLinks_mirror (U : GaugeField (N*2)) :
    fermionLinks (mirrorFineLinks U) = mirrorLinks (fermionLinks U) := by
  funext ⟨x,i⟩
  by_cases hi : i = 3
  · subst i
    simp only [fermionLinks,mirrorFineLinks,mirrorLinks,if_true,mul_inv_rev,
      fineSite_coarseMirror,site_twice,fineMirror_step_time,sub_add_cancel]
  · simp only [fermionLinks,mirrorFineLinks,mirrorLinks,if_neg hi,
      fineSite_coarseMirror,fineMirror_step_space _ hi]

theorem mem_traceInterior_mirror (hN : Even N.val) (r : ℕ) (x : Lattice N) :
    x ∈ traceInterior N 3 r 0 (N.val/2) ↔
    coarseMirror x ∈ traceInterior N 3 r (N.val/2) N.val := by
  rw [mem_traceInterior,mem_traceInterior,coarseMirror_val]
  obtain ⟨n,hn⟩ := hN
  have hx := ZMod.val_lt (x 3)
  omega

theorem mem_traceStrip_mirror (hN : Even N.val) (r : ℕ) (x : Lattice N) :
    x ∈ traceStrip N 3 r ↔ coarseMirror x ∈ traceStrip N 3 r := by
  have h := mem_traceInterior_mirror hN r (coarseMirror x)
  rw [coarseMirror_twice] at h
  rw [mem_traceStrip,mem_traceStrip,mem_traceInterior_mirror hN r x,h,and_comm]

theorem traceInterior_mirror_sum (hN : Even N.val) (r : ℕ) (f g : Lattice N → ℝ)
    (h : ∀ x, f (coarseMirror x) = g x) :
    (∑ x ∈ traceInterior N 3 r 0 (N.val/2), g x) =
    ∑ x ∈ traceInterior N 3 r (N.val/2) N.val, f x := by
  have hf : Function.Involutive (coarseMirror (N:=N)) := coarseMirror_twice
  exact Finset.sum_bijective coarseMirror hf.bijective (mem_traceInterior_mirror hN r)
    (fun x _ => (h x).symm)

/-- Conditional only on covariance of the local diagonal under the spin
reflection. No positivity or regularity hypothesis enters the reindexing. -/
theorem traceInterior_mirror (hN : Even N.val) (cut : Lattice N) (u : ℝ) (k : ℕ)
    (U : GaugeField (N*2))
    (h : ∀ x, traceSite cut u k U (coarseMirror x) = traceSite cut u k (mirrorFineLinks U) x) :
    traceSum cut u k (mirrorFineLinks U) (traceInterior N 3 (2+k*2) 0 (N.val/2)) =
      traceSum cut u k U (traceInterior N 3 (2+k*2) (N.val/2) N.val) :=
  traceInterior_mirror_sum hN _ _ _ h

theorem traceStrip_mirror (hN : Even N.val) (cut : Lattice N) (u : ℝ) (k : ℕ)
    (U : GaugeField (N*2))
    (h : ∀ x, traceSite cut u k U (coarseMirror x) = traceSite cut u k (mirrorFineLinks U) x) :
    traceSum cut u k (mirrorFineLinks U) (traceStrip N 3 (2+k*2)) =
      traceSum cut u k U (traceStrip N 3 (2+k*2)) := by
  have hf : Function.Involutive (coarseMirror (N:=N)) := coarseMirror_twice
  exact Finset.sum_bijective coarseMirror hf.bijective (mem_traceStrip_mirror hN _)
    (fun x _ => (h x).symm)

end
end Paper.Reflection
#print axioms Paper.Reflection.fermionLinks_mirror
#print axioms Paper.Reflection.mirrorFineLinks_twice
#print axioms Paper.Reflection.traceInterior_mirror
#print axioms Paper.Reflection.traceStrip_mirror
