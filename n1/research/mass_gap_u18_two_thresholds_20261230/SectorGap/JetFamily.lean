import SectorGap.JetMaxwell

/-!
# Superposition in the colour and exterior coefficient spaces

For the gauge potential the map out of ℂ is only real linear. For
the gluino the colour map for each Grassmann generator is complex
linear. Both index sets of plane polynomials are arbitrary finite sets.
-/

noncomputable section
open scoped ContDiff

namespace SectorGap.Jet

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} [Fintype ι] {m : ℕ}

def derivAt (i : Fin 4) (f : Point → E) (x : Point) :=
  fderiv ℝ f x (Pi.single i 1)

theorem derivAt_sum {f : ι → Point → E} (hf : ∀ z, Differentiable ℝ (f z))
    (i : Fin 4) (x : Point) :
    derivAt i (fun y => ∑ z, f z y) x = ∑ z, derivAt i (f z) x := by
  unfold derivAt
  rw [fderiv_sum (fun z _ => hf z x),ContinuousLinearMap.sum_apply]

theorem derivAt_map (B : ℂ →L[ℝ] E) {f : Scalar} (h : Differentiable ℝ f)
    (i : Fin 4) (x : Point) :
    derivAt i (fun y => B (f y)) x = B (d i f x) := by
  rw [derivAt,fderiv_comp' x B.differentiableAt (h x),B.fderiv]
  rfl

abbrev Colour := Fin 3 → ℝ
abbrev OddColour := Fin 3 → ℂ

structure Photon where
  p : Four
  h : Four
  n : ℕ
  nullP : dot p p = 0
  orth : dot p h = 0
  colour : ℂ →L[ℝ] Colour

def Photon.left (u v w : Spinor) (n : ℕ) (B : ℂ →L[ℝ] Colour) : Photon :=
  ⟨momentum u v,momentum u w,n,null u v,perp_left u v w,B⟩

def Photon.right (u v z : Spinor) (n : ℕ) (B : ℂ →L[ℝ] Colour) : Photon :=
  ⟨momentum u v,momentum z v,n,null u v,perp_right u v z,B⟩

def Photon.A (q : Photon) (i : Fin 4) (x : Point) :=
  q.colour (potential q.p q.h q.n i x)

theorem Photon.smooth (q : Photon) (i : Fin 4) : ContDiff ℝ ∞ (q.A i) :=
  q.colour.contDiff.comp (potential_smooth q.p q.h q.n i)

theorem Photon.curl (q : Photon) (i j : Fin 4) (x : Point) :
    derivAt i (q.A j) x - derivAt j (q.A i) x =
      q.colour (form q.p q.h i j * plane q.p q.n x) := by
  have h (a : Fin 4) := (potential_smooth q.p q.h q.n a).differentiable (by simp)
  unfold A
  rw [derivAt_map _ (h j),derivAt_map _ (h i),← map_sub,Jet.curl]

def gauge (a : ι → Photon) (i : Fin 4) (x : Point) := ∑ z, (a z).A i x

theorem gauge_smooth (a : ι → Photon) (i : Fin 4) : ContDiff ℝ ∞ (gauge a i) :=
  ContDiff.sum fun z _ => (a z).smooth i

theorem gauge_radial (a : ι → Photon) (x : Point) (c : Fin 3) :
    ∑ i, x i * gauge a i x c = 0 := by
  have aux : ∑ i, x i • gauge a i x = 0 := by
    simp only [gauge,Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun z _ => ?_
    have r := congrArg (a z).colour (radial (a z).p (a z).h (a z).n x)
    simpa only [Photon.A,← Complex.real_smul,map_sum,map_smul,map_zero] using r
  simpa only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.zero_apply] using
    congrFun aux c

theorem gauge_curl (a : ι → Photon) (i j : Fin 4) (x : Point) :
    derivAt i (gauge a j) x - derivAt j (gauge a i) x =
      ∑ z, (a z).colour (form (a z).p (a z).h i j * plane (a z).p (a z).n x) := by
  have h (b : Fin 4) (z : ι) := ((a z).smooth b).differentiable (by simp)
  unfold gauge
  rw [derivAt_sum (h j),derivAt_sum (h i),← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun z _ => (a z).curl i j x

theorem gauge_maxwell (a : ι → Photon) (j : Fin 4) (x : Point) :
    ∑ i, derivAt i (fun y => derivAt i (gauge a j) y - derivAt j (gauge a i) y) x = 0 := by
  let f (i : Fin 4) (z : ι) : Scalar :=
    fun y => form (a z).p (a z).h i j * plane (a z).p (a z).n y
  have df (i : Fin 4) (z : ι) : Differentiable ℝ (f i z) :=
    (differentiable_const _).mul (plane_diff _ _)
  have dc (i : Fin 4) (z : ι) : Differentiable ℝ (fun y => (a z).colour (f i z y)) :=
    (a z).colour.differentiable.comp (df i z)
  have per (i : Fin 4) :
      derivAt i (fun y => derivAt i (gauge a j) y - derivAt j (gauge a i) y) x =
        ∑ z, (a z).colour (d i (f i z) x) := by
    simp only [gauge_curl]
    rw [derivAt_sum (dc i)]
    exact Finset.sum_congr rfl fun z _ => derivAt_map _ (df i z) i x
  simp only [per]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun z _ => ?_
  rw [← map_sum]
  have dz := divergence (a z).nullP (a z).orth (a z).n j x
  simp only [curl] at dz
  exact (congrArg (a z).colour dz).trans (map_zero _)

structure Fermion (m : ℕ) where
  p : Four
  s : Four
  n : ℕ
  colour : Fin m → ℂ →L[ℂ] OddColour

def Fermion.strand (b : Fermion m) (k : Fin m) (β : Fin 4) (x : Point) :=
  b.colour k (b.s β * plane b.p b.n x)

theorem Fermion.smooth (b : Fermion m) (k : Fin m) (β : Fin 4) :
    ContDiff ℝ ∞ (b.strand k β) :=
  ((b.colour k).restrictScalars ℝ).contDiff.comp (contDiff_const.mul (plane_smooth b.p b.n))

theorem Fermion.derive (b : Fermion m) (k : Fin m) (β i : Fin 4) (x : Point) :
    derivAt i (b.strand k β) x = b.colour k ((b.p i * b.s β) * prev b.p b.n x) := by
  have h : Differentiable ℝ (fun y => b.s β * plane b.p b.n y) :=
    (differentiable_const _).mul (plane_diff _ _)
  refine (derivAt_map ((b.colour k).restrictScalars ℝ) h i x).trans ?_
  rw [d_const_mul _ (plane_diff _ _),d_plane]
  apply congrArg (b.colour k)
  ring

def gluino (b : ι → Fermion m) (k : Fin m) (β : Fin 4) (x : Point) :=
  ∑ z, (b z).strand k β x

theorem gluino_smooth (b : ι → Fermion m) (k : Fin m) (β : Fin 4) :
    ContDiff ℝ ∞ (gluino b k β) :=
  ContDiff.sum fun z _ => (b z).smooth k β

theorem dirac (b : ι → Fermion m) (γ : Fin 4 → Fin 4 → ℂ)
    (h : ∀ z, ∑ i, ∑ β, γ i β * ((b z).p i * (b z).s β) = 0)
    (k : Fin m) (x : Point) :
    ∑ i, ∑ β, γ i β • derivAt i (gluino b k β) x = 0 := by
  have df (β : Fin 4) (z : ι) := ((b z).smooth k β).differentiable (by simp)
  have step (i β : Fin 4) : γ i β • derivAt i (gluino b k β) x =
      ∑ z, (b z).colour k ((γ i β * ((b z).p i * (b z).s β)) * prev (b z).p (b z).n x) := by
    unfold gluino
    rw [derivAt_sum (df β),Finset.smul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Fermion.derive,← map_smul,smul_eq_mul,mul_assoc (γ i β)]
  simp only [step]
  conv_lhs =>
    arg 2
    ext i
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun z _ => ?_
  simp only [← map_sum,← Finset.sum_mul,h z,zero_mul,map_zero]

end SectorGap.Jet

#print axioms SectorGap.Jet.derivAt_sum
#print axioms SectorGap.Jet.derivAt_map
#print axioms SectorGap.Jet.Photon.smooth
#print axioms SectorGap.Jet.Photon.curl
#print axioms SectorGap.Jet.gauge_smooth
#print axioms SectorGap.Jet.gauge_radial
#print axioms SectorGap.Jet.gauge_curl
#print axioms SectorGap.Jet.gauge_maxwell
#print axioms SectorGap.Jet.Fermion.smooth
#print axioms SectorGap.Jet.Fermion.derive
#print axioms SectorGap.Jet.gluino_smooth
#print axioms SectorGap.Jet.dirac
