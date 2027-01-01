import B7ActualOldOriginalAPMassiveInverseTransport432

/-! Finite polynomial approximation of actual original overlap complement.
Propagation uses the same literal physical nonwrapping cone, not abstract
replacement lattice or an unproved decay model. -/
noncomputable section
namespace B7ActualOldOriginalObsGauge
open XuGap.ActualFiniteSU2OverlapU01 Polynomial LatticeGap
open scoped Matrix BigOperators
variable {n:ℕ}[NeZero n]

def ConePropagates (r:ℕ)(A:Op n):Prop:=∀k i j,A i j≠0→SafeCone (r+k) i.1→SafeCone k j.1

theorem coneProp_id:ConePropagates 0 (1:Op n):=by
  intro k i j h hs
  have he:i=j:=by by_contra hn;simp [Matrix.one_apply,hn] at h
  simpa [he] using hs

theorem coneProp_promote {r s:ℕ}{A:Op n}(h:ConePropagates r A)(hle:r≤s):ConePropagates s A:=by
  intro k i j ha hs
  exact h k i j ha (hs.mono (by omega))

theorem coneProp_mul {r s:ℕ}{A B:Op n}(ha:ConePropagates r A)(hb:ConePropagates s B):ConePropagates (r+s) (A*B):=by
  intro k i j h hs
  have hex:∃q:Slot n,A i q*B q j≠0:=by
    by_contra! hn
    exact h (by simp [Matrix.mul_apply,hn])
  obtain ⟨q,hq⟩:=hex
  have hqcone:SafeCone (s+k) q.1:=ha (s+k) i q (left_ne_zero_of_mul hq) (by simpa [Nat.add_assoc] using hs)
  exact hb k q j (right_ne_zero_of_mul hq) hqcone

theorem coneProp_power {r:ℕ}{A:Op n}(ha:ConePropagates r A)(k:ℕ):ConePropagates (r*k) (A^k):=by
  induction k with
  | zero=>simpa using (coneProp_id (n:=n))
  | succ k ih=>rw [pow_succ,Nat.mul_succ];exact coneProp_mul ih ha

theorem coneProp_smul {r:ℕ}{A:Op n}(ha:ConePropagates r A)(c:ℂ):ConePropagates r (c • A):=by
  intro k i j h hs
  have h':A i j≠0:=by intro hz;exact h (by simp [Matrix.smul_apply,hz])
  exact ha k i j h' hs

theorem coneProp_sum {ι:Type*}(s:Finset ι){r:ℕ}(A:ι→Op n)(ha:∀k∈s,ConePropagates r (A k)):
    ConePropagates r (∑k∈s,A k):=by
  intro k i j h hs
  have hex:∃a∈s,A a i j≠0:=by
    by_contra! h0
    exact h (by rw [Matrix.sum_apply];exact Finset.sum_eq_zero h0)
  obtain ⟨a,hm,hn⟩:=hex
  exact ha a hm k i j hn hs

theorem coneProp_sub {r:ℕ}{A B:Op n}(ha:ConePropagates r A)(hb:ConePropagates r B):ConePropagates r (A-B):=by
  intro k i j h hs
  by_cases hA:A i j=0
  · have hB:B i j≠0:=by intro hz;exact h (by simp [Matrix.sub_apply,hA,hz])
    exact hb k i j hB hs
  · exact ha k i j hA hs

theorem coneProp_wilsonH_A (U:Config n):ConePropagates 1 (wilsonH U):=by
  intro k i j h hs
  have hn:Near i.1 j.1:=by by_contra h0;exact h (actual_offNear_wilsonH U i j h0).1
  have he:SafeCone (k+1) i.1:=by simpa [Nat.add_comm] using hs
  exact he.2 _ hn

theorem coneProp_wilsonH_P (U:Config n):ConePropagates 1 (Magnetic.wilsonH U):=by
  intro k i j h hs
  have hn:Near i.1 j.1:=by by_contra h0;exact h (actual_offNear_wilsonH U i j h0).2
  have he:SafeCone (k+1) i.1:=by simpa [Nat.add_comm] using hs
  exact he.2 _ hn

theorem coneProp_polynomial {H:Op n}(h:ConePropagates 1 H)(p:ℂ[X]):ConePropagates p.natDegree (aeval H p):=by
  rw [aeval_eq_sum_range]
  apply coneProp_sum
  intro k hk
  apply coneProp_smul
  have hp:=coneProp_power h k
  apply coneProp_promote hp
  simpa using Finset.mem_range.mp hk

theorem coneProp_partial {H:Op n}(h:ConePropagates 1 H)(R:ℕ):ConePropagates (2*R) (partialPolarity H R):=by
  rw [←partialPolarityPoly_eval]
  exact coneProp_promote (coneProp_polynomial h _) (partialPolarityPoly_degree R)

theorem coneProp_chir:ConePropagates 0 (chir:Op n):=by
  intro k i j h hs
  have he:i.1=j.1:=by by_contra hn;exact h (by simp [chir,liftSpin,hn])
  simpa [he] using hs

def complementPartial (H:Op n)(R:ℕ):Op n:=(1/2:ℂ) • (1-chir*partialPolarity H R)

theorem coneProp_complementPartial {H:Op n}(h:ConePropagates 1 H)(R:ℕ):ConePropagates (2*R) (complementPartial H R):=by
  unfold complementPartial
  apply coneProp_smul
  apply coneProp_sub (coneProp_promote coneProp_id (by omega))
  simpa only [zero_add] using coneProp_mul coneProp_chir (coneProp_partial h R)

theorem actual_AP_complementPartial_local (U:Config n)(R:ℕ)(i j:Slot n)(h:SafeCone (2*R) i.1):
    complementPartial (wilsonH U) R i j=complementPartial (Magnetic.wilsonH U) R i j:=by
  have he:((chir:Op n)*partialPolarity (wilsonH U) R) i j=((chir:Op n)*partialPolarity (Magnetic.wilsonH U) R) i j:=by
    unfold chir
    apply liftSpin_mul_rowCongr
    intro q hq
    exact actual_AP_partialPolarity_local U R q j (hq ▸ h)
  simp only [complementPartial,Matrix.smul_apply,Matrix.sub_apply,he]

theorem actual_AP_complementPartial_power_local (U:Config n)(R k:ℕ)(i j:Slot n)(h:SafeCone ((2*R)*k) i.1):
    (complementPartial (wilsonH U) R^k) i j=(complementPartial (Magnetic.wilsonH U) R^k) i j:=by
  induction k generalizing i with
  | zero=>simp
  | succ k ih=>
    rw [pow_succ',pow_succ']
    simp only [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro q _
    have hrow:=actual_AP_complementPartial_local U R i q (h.mono (by rw [Nat.mul_succ];omega))
    rw [←hrow]
    by_cases hn:complementPartial (wilsonH U) R i q=0
    · simp [hn]
    · have hq:SafeCone ((2*R)*k) q.1:=coneProp_complementPartial (coneProp_wilsonH_A U) R _ i q hn (by simpa [Nat.mul_succ,Nat.add_comm] using h)
      rw [ih q hq]
end B7ActualOldOriginalObsGauge
#print axioms B7ActualOldOriginalObsGauge.actual_AP_complementPartial_power_local
