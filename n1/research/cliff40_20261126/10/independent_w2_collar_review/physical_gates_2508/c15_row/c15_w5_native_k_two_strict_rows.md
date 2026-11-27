# C15 two rigorous native fixed-output K evaluations in the actual strict U1 row

Original N6→2 fixed-V native source/geometry/label weights and the
identified fine conditional row e=((1,0,0,0),axis0) from
c15_w5_native_intercell_derivative.md
ce693c46966a721a2a2235411e6ef96d2f3bb9be313f5ff4a28d92540774822f.
Use actual L=3, J=4, R=21, n=43^4, frame_cut δ=1/(512 n²),
predictor_cut=1/2. Other fine links I. Two marked positive spatial
outputs V=T=iσ1 on axis1 at the coarse time pair a=(0,0,0,0)
and b=(3,0,0,0) in fine indices; all other original V=I.
These are **full complete-tag K evaluations**, not statements
about Pfaffian or a mass interval. Physical K excludes its
prefactor-independent Wilson/Pf as appropriate for this input.

**Exact strict branch range on this physical row, including a hard limit.**
The abelian defect is U_e=exp(tT). Each box path's angle is t times
a count of the selected fine temporal link, with periodic repeats.
Its temporal coordinate cumulative count is f(w)=floor((w−2)/6).
For a via test, the coefficient of t is
 A(f_x−f_0)+B(f_y−f_x)−C(f_y−f_0)
with A,B,C∈{0,1}, indicating spatial matching of the three actual
axis legs. In all possible triples this reduces to zero or a
signed difference between two of f_x,f_y,f_0, so its absolute
value is ≤7 (time interval length 42). The bound 7 is attained
in the root a box: choose x=(-21,1,0,0), y=(21,1,0,0);
the two axial centered routes use temporal first (both match
spatial origin at their temporal legs), and the via x→y route
uses temporal first at spatial offset 1 (doesn't match).
Thus for |t|≤π/7 the actual common strict usesMin condition
for this fine graph holds exactly when 2 sin(7|t|/2)<δ:
upper by the count at every box, necessity by the actual
attained row. This alone rules out use of the strict
minimizing branch for physical large angles on this row.
The verifier below does not guess the OTHER, fallback branch.

Take two explicit actual angles t1=δ/8 and t2=δ/9
(about 2.09e−17 and 1.86e−17). These are roughly 200,000 times
larger than the previously proved local t=1e−22, but remain
very small physically. They rigorously satisfy usesMin for
all boxes by 7t<δ. True centered minimizers commute with T
by uniqueness and native equivariance. The actual Best
connector uses the normalized weighted quaternion mean in
the same torus whenever its real part exceeds 1/2 (proved
by small connector angles below). Thus all labels remain
present with exactly their original uniform probabilities,
and their true predictors agree within the branch. The
full label sum then evaluates to the true original noise
product, without a dropped prior normalization.

**Remainder from actual stationarity, not a score fit.**
Write α_x for actual centered frame angles. Raw minimizer
chord from original absolute trial/one root pair gives
|α_x|≤88nR|t| as before. The actual frame stationarity
equations give α_x−mean α+t B_x equal to a sine-linearization
error bounded by (A+7|t|)^3/6, where A=osc_x α_x and B_x
is the actual average route count. (At fixed physical fine
link, every path count abs≤7.) Taking the difference of
two equations and using osc B≤14 yields
   A≤14|t|+(A+7|t|)^3/3.
From the original a priori bound, A+7|t|<10^-5 on the
chosen two inputs. Absorb the cubic term to conclude
A≤15|t|. Then subtract the center equation to get pointwise
   |α_x−t(B_0−B_x)|≤(22^3/3)|t|³.
The angles of all true connectors lie within ±33|t|
(two frame angles and length-three temporal segment at
most 3|t|). In a weighted quaternion mean in that arc,
the actual argument φ_e also lies there and satisfies
E_w sin(χ−φ_e)=0. Applying the same sine remainder
gives |φ_e−t λ_e|≤60000 |t|³ for each of the actual
64 coarse labels, where λ_e is the computed linear
route average (two frame errors plus 66³/6).

**Two certified complete native evaluations.** The actual time
reflection x0↦3−x0 maps this one perturbed fine positive edge
to its inverse, preserves the marked positive spatial axis,
and swaps the two V=T marked output labels. Native all-order
frames, centered routes and symmetric roll weights respect
this reflection by exact original uniqueness of frame/Best.
A global SU2 conjugation that negates T sends U_e(t)→U_e(-t)
and negates the torus predictor's angle on each same edge.
Therefore the two marked spatial output alignment terms
cancel EXACTLY at each t, not only to first order.
(The AP seam is irrelevant for the gauge K; no fermion
symmetry under this reflection is needed.) All other real
V=I labels contribute cos φ_e to log K. Thus
 log[K(t)/K(0)]/z = Σ_{V=I}(cos φ_e−1)
and K(0)=exp(62 z)/Z_S3(z)^64 with the actual noise
normalizer Z_S3(z)=2I_1(z)/z (probability sphere Haar).

The exact original linear sensitivities across all 64 labels
computed by separable 24-order/roll count give
  S=Σ_{V=I}λ_e² =
     127690999418161738628203/1301512594539892159224801.
Max |λ_e|<1. Combining |φ_e−tλ_e|≤60000|t|³ with the
cosine fourth remainder and |φ_e|≤33|t| gives per row
quartic error ≤(17·60000+33^4/24)|t|⁴, and all 62 pay
<10^8|t|⁴. Hence the exact true full native intervals are
 K(t_i) ∈ K(0)·exp( z t_i² [−S/2−10^8t_i²,−S/2+10^8t_i²] ),
 for i=1,2.
The lower and upper expressions are real exact bounded
evaluations; do not subtract binary64 nearly-equal K values.
Both independently imply log[K(t)/K(0)]/(z t²)
strictly in (−0.049055,−0.049054). Replay uses Fraction with
the real exact original native pattern and all true ordered
axis route counts. It validates parameter and remainder
constants and the true linear coefficients (without forced
numerical optimization over 43^4 frames).

This evaluates two specified true native rows without tag or
contrast surrogate. It cannot support the large intercell
angle band in the actual signed-mass problem: this exact
strict-branch geometry forbids that at the stated frame cutoff.
There a complete actual FALLBACK/native angular K proof with
all dependent tags is mandatory. A larger frame_cut would
change the native measure and needs independent Branches and
same-law review. No samples, GPU, Git or Calendar.

