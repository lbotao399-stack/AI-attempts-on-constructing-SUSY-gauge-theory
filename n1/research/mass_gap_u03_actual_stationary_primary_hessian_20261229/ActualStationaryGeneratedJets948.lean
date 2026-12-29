import XuGap.NativeStationaryInverseJets947

/-! Literal finite degree register of original Stationary and Curved
compression. Degree fields are Taylor coefficients, not derivatives.
All lower projected input/output rows are retained. -/
noncomputable section
namespace XuGap.ActualStationaryGeneratedJets948
variable {R : Type*} [Ring R]

structure Jet where
  c0 : R
  c1 : R
  c2 : R

def add (A B : Jet (R:=R)) : Jet (R:=R) := ⟨A.c0+B.c0,A.c1+B.c1,A.c2+B.c2⟩
def sub (A B : Jet (R:=R)) : Jet (R:=R) := ⟨A.c0-B.c0,A.c1-B.c1,A.c2-B.c2⟩
def neg (A : Jet (R:=R)) : Jet (R:=R) := ⟨-A.c0,-A.c1,-A.c2⟩
def one : Jet (R:=R) := ⟨1,0,0⟩
def mul (A B : Jet (R:=R)) : Jet (R:=R) :=
  ⟨A.c0*B.c0,A.c0*B.c1+A.c1*B.c0,A.c0*B.c2+A.c1*B.c1+A.c2*B.c0⟩
def triple (A B C : Jet (R:=R)) : Jet (R:=R) := mul (mul A B) C

theorem triple1 (A B C : Jet (R:=R)) : (triple A B C).c1 =
    A.c0*B.c0*C.c1+A.c0*B.c1*C.c0+A.c1*B.c0*C.c0 := by
  simp only [triple,mul]; noncomm_ring

theorem triple2 (A B C : Jet (R:=R)) : (triple A B C).c2 =
    A.c0*B.c0*C.c2+A.c0*B.c1*C.c1+A.c1*B.c0*C.c1+
    A.c0*B.c2*C.c0+A.c1*B.c1*C.c0+A.c2*B.c0*C.c0 := by
  simp only [triple,mul]; noncomm_ring

theorem inv1 (Z Q : Jet (R:=R)) (h : mul Z Q = one) (hq : Q.c0*Z.c0=1) :
    Q.c1 = -(Q.c0*Z.c1*Q.c0) := by
  exact XuGap.NativeStationaryInverseJets947.inverse_first_jet _ _ _ _ hq
    (congrArg Jet.c1 h)

theorem inv2 (Z Q : Jet (R:=R)) (h : mul Z Q = one) (hq : Q.c0*Z.c0=1) :
    Q.c2 = Q.c0*Z.c1*Q.c0*Z.c1*Q.c0-Q.c0*Z.c2*Q.c0 := by
  have h1 := inv1 Z Q h hq
  have h2 : Z.c0*Q.c2+Z.c1*Q.c1+Z.c2*Q.c0=0 := congrArg Jet.c2 h
  have hh := congrArg (fun X:R => Q.c0*X) h2
  change Q.c0*(Z.c0*Q.c2+Z.c1*Q.c1+Z.c2*Q.c0)=Q.c0*0 at hh
  simp only [mul_add,←mul_assoc Q.c0 Z.c0, hq, one_mul,mul_zero] at hh
  rw [h1] at hh
  calc
    Q.c2 = Q.c2 - 0 := by rw [sub_zero]
    _ = Q.c2-(Q.c2+Q.c0*(Z.c1*(-(Q.c0*Z.c1*Q.c0)))+Q.c0*(Z.c2*Q.c0)) := by
      rw [show Q.c2+Q.c0*(Z.c1*(-(Q.c0*Z.c1*Q.c0)))+Q.c0*(Z.c2*Q.c0)=0 by
        simpa only [mul_assoc] using hh]
    _ = _ := by noncomm_ring

/-- R, P and R† are the same full compressed Gram jets; D†/D
are the same coarse empty-slot column jets of Curved(4). -/
def gram (r p rd : Jet (R:=R)) := triple r p rd

def coarseOutput (H Dd Q D : Jet (R:=R)) : Jet (R:=R) :=
  neg (triple (sub one H) (triple Dd Q D) H)

def lowerOutput (H G : Jet (R:=R)) : Jet (R:=R) := triple (sub one H) G H

def unmatched (H Dd Q D G : Jet (R:=R)) : Jet (R:=R) :=
  sub (coarseOutput H Dd Q D) (lowerOutput H G)

/-- Matching lower coefficients before identifying a leading
coarse particle-hole block is essential. -/
theorem projected_leading1 (H Y : Jet (R:=R)) (hY : triple (sub one H) Y H = Y)
    (h0 : Y.c0=0) : (1-H.c0)*Y.c1*H.c0 = Y.c1 := by
  have h := congrArg Jet.c1 hY
  rw [triple1] at h
  simpa [sub,one,h0] using h

theorem projected_leading2 (H Y : Jet (R:=R)) (hY : triple (sub one H) Y H = Y)
    (h0 : Y.c0=0) (h1 : Y.c1=0) : (1-H.c0)*Y.c2*H.c0 = Y.c2 := by
  have h := congrArg Jet.c2 hY
  rw [triple2] at h
  simpa [sub,one,h0,h1] using h

omit [Ring R] in
theorem jet_ext (A B : Jet (R:=R)) (h0 : A.c0=B.c0) (h1 : A.c1=B.c1) (h2 : A.c2=B.c2) : A=B := by
  cases A; cases B; simp_all

/-- Literal unmatched projected graph can be written as one common
projector sandwich; no independently assumed projection of H_k. -/
theorem unmatched_sandwich (H Dd Q D G : Jet (R:=R)) :
    unmatched H Dd Q D G = triple (sub one H) (sub (neg (triple Dd Q D)) G) H := by
  apply jet_ext <;> simp only [unmatched,coarseOutput,lowerOutput,triple,mul,sub,neg,one] <;> noncomm_ring

theorem project_sandwich (H K : Jet (R:=R)) (hH : mul H H=H) :
    triple (sub one H) (triple (sub one H) K H) H = triple (sub one H) K H := by
  have ha : ∀ A B C : Jet (R:=R), mul (mul A B) C = mul A (mul B C) := by
    intro A B C
    apply jet_ext <;> simp only [mul] <;> noncomm_ring
  have hb : mul (sub one H) (sub one H) = sub one H := by
    cases H with
    | mk x y z =>
      have h0 : x*x=x := congrArg Jet.c0 hH
      have h1 : x*y+y*x=y := congrArg Jet.c1 hH
      have h2 : x*z+y*y+z*x=z := congrArg Jet.c2 hH
      apply jet_ext <;> simp only [mul,sub,one]
      · calc
          _ = 1-x-x+x*x := by noncomm_ring
          _ = _ := by rw [h0]; abel
      · calc
          _ = -y-y+(x*y+y*x) := by noncomm_ring
          _ = _ := by rw [h1]; abel
      · calc
          _ = -z-z+(x*z+y*y+z*x) := by noncomm_ring
          _ = _ := by rw [h2]; abel
  -- Combine the two identical occupied/complementary projectors
  unfold triple
  rw [←ha (sub one H) (mul (sub one H) K) H,
      ←ha (sub one H) (sub one H) K,hb,ha (mul (sub one H) K) H H,hH]

theorem actual_unmatched_leading1 (H Dd Q D G : Jet (R:=R)) (hH : mul H H=H)
    (h0 : (unmatched H Dd Q D G).c0=0) :
    (1-H.c0)*(unmatched H Dd Q D G).c1*H.c0 = (unmatched H Dd Q D G).c1 := by
  apply projected_leading1 _ _ _ h0
  rw [unmatched_sandwich]
  exact project_sandwich _ _ hH

theorem actual_unmatched_leading2 (H Dd Q D G : Jet (R:=R)) (hH : mul H H=H)
    (h0 : (unmatched H Dd Q D G).c0=0) (h1 : (unmatched H Dd Q D G).c1=0) :
    (1-H.c0)*(unmatched H Dd Q D G).c2*H.c0 = (unmatched H Dd Q D G).c2 := by
  apply projected_leading2 _ _ _ h0 h1
  rw [unmatched_sandwich]
  exact project_sandwich _ _ hH

end XuGap.ActualStationaryGeneratedJets948
end

#print axioms XuGap.ActualStationaryGeneratedJets948.triple1
#print axioms XuGap.ActualStationaryGeneratedJets948.triple2
#print axioms XuGap.ActualStationaryGeneratedJets948.inv1
#print axioms XuGap.ActualStationaryGeneratedJets948.inv2
#print axioms XuGap.ActualStationaryGeneratedJets948.projected_leading1
#print axioms XuGap.ActualStationaryGeneratedJets948.projected_leading2

#print axioms XuGap.ActualStationaryGeneratedJets948.actual_unmatched_leading1
#print axioms XuGap.ActualStationaryGeneratedJets948.actual_unmatched_leading2
