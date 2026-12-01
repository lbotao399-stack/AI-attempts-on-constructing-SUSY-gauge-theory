-- SPDX-License-Identifier: Apache-2.0
import YM.Branch.Slide

/-! Compare the two open sides of an October lattice ribbon with its true endpoint links. -/
set_option autoImplicit false
noncomputable section
namespace OctoberRecovery
open YM YM.Lattice YM.Wilson

section
variable {R K : Type*} [AddCommGroup R] [One R] [Group K]

theorem step_intertwiner (d : Step) (U V : Links R K) (t : Four R → K) (x : Four R)
    (h : U (d.used x) * t ((d.used x).1 + step d.dir) = t (d.used x).1 * V (d.used x)) :
    d.read U x * t (x + d.vec) = t x * d.read V x := by
  rcases d with ⟨i, flag⟩
  cases flag
  · simpa [Step.read, Step.used, Step.vec] using h
  · simp only [Step.used, if_true, sub_add_cancel] at h
    simp only [Step.read, Step.used, if_true, Step.vec, ← sub_eq_add_neg]
    calc
      _ = (U (x-step i,i))⁻¹ * (t (x-step i) * V (x-step i,i)) * (V (x-step i,i))⁻¹ := by group
      _ = _ := by rw [← h]; group

theorem recovered_step_gauge_read (d : Step) (t : Four R → K) (U : Links R K) (x : Four R) :
    d.read (gauge t U) x = t x * d.read U x * (t (x+d.vec))⁻¹ := by
  have link : gauge t U (d.used x) * t ((d.used x).1 + step d.dir) =
      t (d.used x).1 * U (d.used x) := by
    have axis : (d.used x).2 = d.dir := by simp [Step.used]; split <;> rfl
    simp [Lattice.gauge,axis]
  rw [← step_intertwiner d (gauge t U) U t x link]
  group

theorem recovered_travel_gauge (t : Four R → K) (U : Links R K) (x : Four R) (w : Walk) :
    travel (gauge t U) x w = t x * travel U x w * (t (stop x w))⁻¹ := by
  have commute (y : Four R) (v : Walk) :
      travel (gauge t U) y v * t (stop y v) = t y * travel U y v := by
    induction v generalizing y with
    | nil => simp [travel, stop]
    | cons d ds ih =>
      simp only [travel, stop, mul_assoc, ih, recovered_step_gauge_read]
      group
  rw [← commute x w]
  group
end

theorem walk_ribbon_chord {G : Gauge} (U V : CoverConfig G) (t : Cover → G.El)
    (x : Cover) (w : Walk) :
    G.chord (travel U x w * t (stop x w) * (travel V x w)⁻¹ * (t x)⁻¹) ≤
      (List.zipWith (fun d y => G.chord
        (d.read U y * t (y+d.vec) * (d.read V y)⁻¹ * (t y)⁻¹)) w (visits x w)).sum := by
  induction w generalizing x with
  | nil => simp [travel, stop, visits]
  | cons d w ih =>
    let y := x + d.vec
    let a := d.read U x
    let b := d.read V x
    let h := travel U y w * t (stop y w) * (travel V y w)⁻¹ * (t y)⁻¹
    let k := a * t y * b⁻¹ * (t x)⁻¹
    have eq : travel U x (d::w) * t (stop x (d::w)) *
        (travel V x (d::w))⁻¹ * (t x)⁻¹ = (a*h*a⁻¹)*k := by
      dsimp [a,b,h,k,y,travel,stop]
      group
    rw [eq]
    have bound := G.chord_triangle (a*h*a⁻¹) k
    rw [G.chord_conj] at bound
    simp only [visits, List.zipWith_cons_cons, List.sum_cons]
    have rest := ih y
    change G.chord h ≤ _ at rest
    change _ ≤ G.chord k + _
    linarith

theorem open_square_chord {G : Gauge} (U : CoverConfig G) (x : Cover) (i j : Axis) :
    |G.chord (U (x+step j,i)) -
      G.chord ((U (x,j))⁻¹ * U (x,i) * U (x+step i,j))| ≤
      G.chord (travel U x (square i j)) := by
  let a := (U (x,j))⁻¹ * U (x,i) * U (x+step i,j)
  let b := U (x+step j,i)
  have price : G.chord (a*b⁻¹) = G.chord (travel U x (square i j)) := by
    have last : x+step i+step j-step i=x+step j := by abel
    have next : x+step i+step j+-step i=x+step j := by abel
    simp only [square,travel,Step.vec_pos,Step.vec_neg,Step.pos_read,Step.neg_read,
      last,next,add_sub_cancel_right,mul_one]
    rw [← G.chord_conj (U (x,j)) (a*b⁻¹)]
    congr 1
    dsimp [a,b]
    group
  rw [← price]
  change |G.chord b-G.chord a| ≤ G.chord (a*b⁻¹)
  have left := G.chord_triangle (a*b⁻¹) b
  have right := G.chord_triangle (a*b⁻¹)⁻¹ a
  rw [show a*b⁻¹*b=a by group] at left
  rw [G.chord_inv,show (a*b⁻¹)⁻¹*a=b by group] at right
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem recovered_axial_variation {G : Gauge} (U : CoverConfig G) {x i j}
    (h : U (x,j)=1) (h' : U (x+step i,j)=1) :
    |G.chord (U (x+step j,i)) - G.chord (U (x,i))| ≤ G.chord (travel U x (square i j)) := by
  simpa [h,h'] using open_square_chord U x i j

#print axioms step_intertwiner
#print axioms recovered_step_gauge_read
#print axioms recovered_travel_gauge
#print axioms walk_ribbon_chord
#print axioms open_square_chord
#print axioms recovered_axial_variation
end OctoberRecovery
