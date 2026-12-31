import TargetReconstruction.Auxiliary.HeatLinks

namespace TargetReconstruction.Step05.HeatCross
open Paper Matrix HeatBlocks HeatLinks
open scoped ComplexConjugate
noncomputable section
variable {N : ℕ+} {k : ℕ}

/-- The nonzero entry in each column of the mirror spin matrix. -/
def eps : Fin 4 → ℂ := ![-1,1,1,-1]
def flip : Fin 4 → Fin 4 := ![3,2,1,0]
def mirror (p : Component N) : Component N := (R p.1,flip p.2.1,p.2.2)
def phase (p : Component N) := eps p.2.1
def P (p : Component N) := HeatLinks.past p.1

def coeff (A B : Spin) (s t : Fin 4) (l r : Bool) :=
  if l then (if r then -(1/2:ℂ) * (B * chargeConj) s t else 0)
  else if r then -(1/2:ℂ) * (chargeConj * B * chargeConj) s t
  else (1/8:ℂ) * (chargeConj * (A - B)) s t

lemma entry (A : FieldOp N) (x s a y t b l r) :
    kernel (onSpin chargeConj) A ((x,s,a),l) ((y,t,b),r) =
      coeff (block A x a y b) (block A y b x a)ᴴ s t l r := by
  have sub : block (A - star A) x a y b = block A x a y b - block (star A) x a y b := rfl
  unfold coeff
  rw [← adj, ← sub, ← left, ← right, ← left, ← right]
  rfl

/-- Four spin rows for each plane and each intermediate colour. -/
def Q (w : Bool) (u s : Fin 4) (l : Bool) : ℂ :=
  if l then (1/2:ℂ) * (chargeConj * ((1 : Spin) + (if w then (1:ℂ) else -1) • gamma 3)) u s
  else (1/2:ℂ) * (1 : Spin) u s

def gram (w : Bool) (s t : Fin 4) (l r : Bool) : ℂ :=
  ∑ u, conj (Q w u s l) * Q w u t r

def mate : Fin 4 → Fin 4 := ![1,0,3,2]
def weight : Fin 4 → ℂ := ![1,-1,-1,1]

lemma cl (A : Spin) (s t : Fin 4) : (chargeConj * A) s t = weight s * A (mate s) t := by
  rw [Matrix.mul_apply,Fin.sum_univ_four]
  fin_cases s <;> simp [chargeConj,weight,mate]

lemma cr (A : Spin) (s t : Fin 4) : (A * chargeConj) s t = -weight t * A s (mate t) := by
  rw [Matrix.mul_apply,Fin.sum_univ_four]
  fin_cases t <;> simp [chargeConj,weight,mate]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
lemma spin (m w : ℂ) (s t : Fin 4) (l r : Bool) :
    sg (eps s) l * (coeff (band 3 (-m) w) (band 3 w (-m)) (flip s) t l r -
      coeff (band 3 w (-m)) (band 3 (-m) w) t (flip s) r l) =
    m * gram false s t l r + w * gram true s t l r := by
  cases l <;> cases r <;>
    simp only [sg,coeff,gram,Q,if_true,Bool.false_eq_true,if_false,cr,cl,Matrix.sub_apply] <;>
    fin_cases s <;> fin_cases t <;>
    simp [eps,flip,weight,mate,band,Fin.sum_univ_four,gamma,Matrix.one_apply,map_ofNat] <;>
    ring

lemma real_pair (A B : F N) (x a y b w) : conj (pair A B x a y b w) = pair A B x a y b w := by
  unfold pair; split <;> simp [real_color]

lemma band_adj {m w : ℂ} (hm : conj m = m) (hw : conj w = w) :
    (band 3 m w)ᴴ = band 3 m w := by
  have u : (gamma 3)ᴴ = gamma 3 := by
    ext s t; fin_cases s <;> fin_cases t <;> simp [gamma]
  simp [band,conjTranspose_smul,hm,hw,u]


abbrev Index (N : ℕ+) := Bool × Site N × Fin 3 × Fin 4

def active (d : Index N) : Prop :=
  HeatLinks.past d.2.1 ∧ if d.1 then d.2.1 + unitStep 3 = R d.2.1 else R d.2.1 + unitStep 3 = d.2.1

instance activeDec : DecidablePred (active (N:=N)) := by
  intro d; unfold active HeatLinks.past; infer_instance

def v (A : F N) (d : Index N) (p : Component N × Bool) : ℂ :=
  if d.2.1 = p.1.1 then
    color A p.1.1 d.1 d.2.2.1 p.1.2.2 * Q d.1 d.2.2.2 p.1.2.1 p.2
  else 0

lemma vanish (A : F N) (d : Index N) (hd : ¬active d) (x : Site N) (hx : HeatLinks.past x) (s a l) :
    v A d ((x,s,a),l) = 0 := by
  rcases d with ⟨w,z,c,u⟩
  by_cases h : z=x
  · subst z
    cases w <;> simp [active,hx] at hd <;> simp [v,color,hd]
  · simp [v,h]

lemma contract (A B : F N) (x : Site N) (s a l) (y : Site N) (t b r) (w : Bool) :
    (∑ z, ∑ c, ∑ u, conj (v A (w,z,c,u) ((x,s,a),l)) * v B (w,z,c,u) ((y,t,b),r)) =
      pair A B x a y b w * gram w s t l r := by
  rw [Finset.sum_eq_single x]
  · by_cases h : x=y
    · subst y
      simp only [v,if_true,map_mul,real_color,pair,gram,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    · simp [v,pair,h]
  · intro z _ h; simp [v,h]
  · simp

lemma rows (A B : F N) (x : Site N) (hx : HeatLinks.past x) (s a l) (y : Site N) (t b r) :
    (∑ d : Subtype (active (N:=N)), conj (v A d ((x,s,a),l)) * v B d ((y,t,b),r)) =
      pair A B x a y b false * gram false s t l r + pair A B x a y b true * gram true s t l r := by
  trans ∑ d : Index N, conj (v A d ((x,s,a),l)) * v B d ((y,t,b),r)
  · rw [← Fintype.sum_subtype_add_sum_subtype active]
    symm; rw [add_eq_left]
    exact Finset.sum_eq_zero fun d _ => by rw [vanish A _ d.property x hx,map_zero,zero_mul]
  · simp only [Fintype.sum_prod_type,Fintype.sum_bool,contract]
    exact add_comm _ _


/-- The antisymmetrized mixed coefficients are the row Gram matrix. -/
lemma mixed {U : Fin k → Fin k → F N} {X : Fin k → F N}
    (e : Even N.val) (g : Glued U X) (i j : Fin k) (p q : T (P (N:=N))) :
    sign phase p * (kernel (onSpin chargeConj) (W (U i j)) (negIdx mirror p) (pos q) -
      kernel (onSpin chargeConj) (W (U i j)) (pos q) (negIdx mirror p)) =
      ∑ d : Subtype (active (N:=N)), conj (v (X i) d (pos p)) * v (X j) d (pos q) := by
  rcases p with ⟨⟨⟨x,s,a⟩,hx⟩,l⟩
  rcases q with ⟨⟨⟨y,t,b⟩,hy⟩,r⟩
  change HeatLinks.past x at hx
  change HeatLinks.past y at hy
  obtain ⟨u,z⟩ := crossing e g i j hx hy a b
  have m : conj (-pair (X i) (X j) x a y b false) = -pair (X i) (X j) x a y b false :=
    by rw [map_neg,real_pair]
  have w := real_pair (X i) (X j) x a y b true
  dsimp only [sign,phase,negIdx,mirror,pos]
  rw [entry,entry,u,z,band_adj m w,band_adj w m,spin,rows _ _ x hx]

example {U : Fin k → Fin k → F N} {X : Fin k → F N}
    (e : Even N.val) (g : Glued U X) (i j : Fin k) (p q : T (P (N:=N))) :
    sign phase p * (kernel (onSpin chargeConj) (W (U i j)) (negIdx mirror p) (pos q) -
      kernel (onSpin chargeConj) (W (U i j)) (pos q) (negIdx mirror p)) =
      ∑ d : Subtype (active (N:=N)), conj (v (X i) d (pos p)) * v (X j) d (pos q) :=
  mixed e g i j p q

end
end TargetReconstruction.Step05.HeatCross
