import Mathlib
namespace XuGap.NativeStationaryGraphHistory947
noncomputable section

variable {I:Type*}

/-- Exact scalar majorant induction for original Stationary (3),(4).
t counts transfers from the fine zero graph. Degree two generation
uses the already bounded degree-one fine AND coarse rows. -/
theorem degree_one_uniform (valid:I→Prop) (depth:I→ℕ) (m:I→ℕ→ℝ)
    (B:ℝ) (hB:0≤B) (hInit:∀ i,valid i→m i 0=0)
    (hStep:∀ i,valid i→∀ t,t<depth i→m i (t+1)≤B+(1/2:ℝ)*m i t)
    (i:I) (hi:valid i) (t:ℕ) (ht:t≤depth i):m i t≤2*B := by
  induction t with
  | zero => rw [hInit i hi]; linarith
  | succ t ih =>
    have hprev:m i t≤2*B:=ih (Nat.le_of_succ_le ht)
    have h:=hStep i hi t (Nat.lt_of_succ_le ht)
    linarith

theorem degree_two_uniform (valid:I→Prop) (depth:I→ℕ) (m1 m2:I→ℕ→ℝ)
    (B1 B2:ℝ) (hB1:0≤B1) (hB2:0≤B2)
    (hInit1:∀ i,valid i→m1 i 0=0) (hInit2:∀ i,valid i→m2 i 0=0)
    (hStep1:∀ i,valid i→∀ t,t<depth i→m1 i (t+1)≤B1+(1/2:ℝ)*m1 i t)
    (hStep2:∀ i,valid i→∀ t,t<depth i→m1 i t≤2*B1→m1 i (t+1)≤2*B1→
      m2 i (t+1)≤B2+(1/2:ℝ)*m2 i t)
    (i:I) (hi:valid i) (t:ℕ) (ht:t≤depth i):
    m1 i t≤2*B1 ∧ m2 i t≤2*B2 := by
  have h1 (s:ℕ) (hs:s≤depth i):m1 i s≤2*B1 :=
    degree_one_uniform valid depth m1 B1 hB1 hInit1 hStep1 i hi s hs
  refine ⟨h1 t ht,?_⟩
  induction t with
  | zero => rw [hInit2 i hi]; linarith
  | succ t ih =>
    have hprev:m2 i t≤2*B2 := ih (Nat.le_of_succ_le ht)
    have h:=hStep2 i hi t (Nat.lt_of_succ_le ht)
      (h1 t (Nat.le_of_succ_le ht)) (h1 (t+1) ht)
    linarith

def combinedMajorant (m1 m2:I→ℕ→ℝ) (depth:I→ℕ) (i:I):ℝ :=
  m1 i (depth i)+m2 i (depth i)

theorem combined_majorant_uniform (valid:I→Prop) (depth:I→ℕ) (m1 m2:I→ℕ→ℝ)
    (B1 B2:ℝ) (hB1:0≤B1) (hB2:0≤B2)
    (hInit1:∀ i,valid i→m1 i 0=0) (hInit2:∀ i,valid i→m2 i 0=0)
    (hStep1:∀ i,valid i→∀ t,t<depth i→m1 i (t+1)≤B1+(1/2:ℝ)*m1 i t)
    (hStep2:∀ i,valid i→∀ t,t<depth i→m1 i t≤2*B1→m1 i (t+1)≤2*B1→
      m2 i (t+1)≤B2+(1/2:ℝ)*m2 i t)
    (i:I) (hi:valid i):combinedMajorant m1 m2 depth i≤2*B1+2*B2 :=
  let h:=degree_two_uniform valid depth m1 m2 B1 B2 hB1 hB2 hInit1 hInit2
    hStep1 hStep2 i hi (depth i) le_rfl
  add_le_add h.1 h.2

end
end XuGap.NativeStationaryGraphHistory947
#print axioms XuGap.NativeStationaryGraphHistory947.degree_one_uniform
#print axioms XuGap.NativeStationaryGraphHistory947.degree_two_uniform
#print axioms XuGap.NativeStationaryGraphHistory947.combined_majorant_uniform
