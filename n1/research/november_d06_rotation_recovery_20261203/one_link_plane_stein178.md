# R178: exact one-link reductions of the tested Wilson plane force

D06 Issue #300 / PR #303, human operator Renko6626. Original native
ChatGPT Astra sign/cofactor lane derivation, organized and audited
at root. Parent `8031da81c4bf9947468958d08c22df756acc2e78`;
observed main `ed62429208e2c7aa478ad453887eff4bdad61bb3`.
Original AP/P Wilson–Majorana, actual plane force of [R177](midpoint_and_plane_force177.md).
This complements [the covariant Hodge reduction](e14_covariant_hodge178.md):
a local identity for a fixed exterior rather than a replacement for
nonlocal action on the tested coefficients.

## 1. The real exterior staple and actual signed test

For a fixed original stored link, represent the fundamental SU(2)
matrix by its real unit quaternion q in S³. Fix all other links. In
the literal Wilson exponent the part depending on q is
`e^(β q·s)`, with the real full staple `s=Σ_μ s_μ`, and two
face staples summed for each μ transverse to the link. This follows
by cyclically starting both of those actual loops with the positive
stored link, representing half the trace of the product by the
scalar part of quaternions. The constant part of the action and
its exterior weight remain unchanged.

Use orthogonal skew quaternion left multiplications I_a by the
three unit imaginary generators. The true left Haar generator
in the normalization T_a=−iσ_a/2 is `X_a(q)=I_a q/2`;
hence the a component of the plane force (gradient of the
deficit E_g, not negative gradient) is
```
 F_μ^a(q)=−X_a(q·s_μ)=q·c_(μ,a),     c_(μ,a)=I_a s_μ/2 .
```
The spin seam does not enter the pure-gauge staple. Let φ(q) be
the unchanged smooth coefficient of this force in the actual
oriented insertion. In particular the signed R177 cofactor,
including `P H^(-1)` as an adjugate at zeros, and the rational
score and both actual scalar factors, can stay *inside* φ.
No sign of φ or of the cofactor is assumed; complex tests can
be treated by real and imaginary parts. The conditional integrals
below apply to the bosonic factor on this held exterior only,
never to a normalized signed conditional of P.

## 2. Transverse term by a Killing field; radial mean and exact derivative

Suppose s≠0. Put n=s/|s|, τ=β|s|, t=q·n,
and split each fixed c=c_∥ n+c_⊥. The field
```
 R_c(q)=t c_⊥ − (q·c_⊥) n
```
is tangent and generates a fixed ordinary rotation of S³,
with Haar divergence zero and `R_c(q·s)=−|s|(q·c_⊥)`.
Integration of its divergence therefore gives the exact transverse
formula in the gauge-only one-link law `μ_s(dq)∝e^(β q·s)dq`:
```
 E_s[(q·c_⊥)φ] = (1/τ) E_s[R_c φ].
```
A version with no 1/τ is available for all s≠0: at fixed t,
q=t n+sqrt(1−t²)ω and ω is uniform on the two-sphere perpendicular
to n. The degree-one angular function ω·c_⊥ has spherical Laplacian
−2 times itself; angular integration by parts gives
```
 E_s[(q·c_⊥)φ] =
 (1/2) E_s[(1−t²)〈c_⊥−(ω·c_⊥)ω, ∇_(S³)φ〉].
```
The apparent ambiguity of ω at the poles lies on a null set
and the vector coefficient is bounded by `|c_⊥|/2`.
Neither formula differentiates the fixed exterior.

The longitudinal part has an explicit residual. Define
```
 w_τ(t)=e^(τt) sqrt(1−t²),          a_τ=E_s t,
 V(q)=n−t q,
 χ_τ(t)= [∫_t^1 (z−a_τ) w_τ(z) dz]/[(1−t²)w_τ(t)].
```
The scalar is nonnegative: use the displayed upper integral
above a_τ and the equal lower integral `∫_(-1)^t (a_τ−z)w_τ dz`
below a_τ. The vector V is `(1−t²)∂_t` at fixed ω, and the
normal weight is w_τ(t)dt times the uniform angular law.
The integrated radial numerator vanishes at each pole, so
one-dimensional integration by parts yields
```
 E_s[t φ] = a_τ E_s[φ] + E_s[χ_τ V φ].
```
For a single tested plane force, the exact combination is
```
 E_s[F_μ^a φ] =
    c_∥ a_τ E_s[φ] + E_s[(τ^(-1) R_c + c_∥ χ_τ V) φ].     (1)
```
Only the indicated derivatives act on φ (Lie coefficients are
held). When reinserted into the full original signed numerator,
multiply each identity by the true pure-gauge one-link
partition and original exterior Boltzmann factor; divide only
by the original full signed Z. No conditional signed division
occurs. If s=0, the exact Haar S³ formula is instead
`E[(q·c)φ]=(1/3)E[〈∇(q·c),∇φ〉]` by the first harmonic
spherical Laplacian, with zero conditional mean.

## 3. Size of the derivative price and the genuine retained mean

For τ≥4, changing variables b=1−t shows
`1−a_τ≤C/τ` from the density `exp(−τb) sqrt(b(2−b))`
on [0,2]. The lower normalizer on b≤1/τ is c τ^(-3/2);
integrating b against the upper envelope gives C τ^(-5/2).
For b≥1/τ, `(log w_τ)'(z)≥τ/2` for every z≤t.
Use the equal lower integral and `a_τ−z≤b+(t−z)`
to bound the numerator divided by w_τ(t) by
`2b/τ+4/τ²≤C b/τ`. For b<1/τ the upper integral has
`w_τ(z)/w_τ(t)≤e` on [t,1] and
`|z−a_τ|≤C/τ`, giving the same bound. Hence
```
 χ_τ(t) ≤ C/[τ(1+t)] .
```
Also `χ_τ(t)≤C` on t≤0 (the lower integral uses
`w_τ(z)≤w_τ(t)` on −1≤z≤t and length 1+t).
Using `|V|²=1−t²`, the derivative vector in the radial
part satisfies `||χ_τ V||∞≤C τ^(-1/2)`, with
`≤C/τ` on t≥0. The actual pure-gauge probability of
t<0 is at most `C τ^(3/2) exp(−τ)` by the same normalizer
bound, so `(E_s |χ_τ V|²)^(1/2)≤C/τ`.
For example the derivative-only sum in (1) is bounded by
`C |c|/τ (E_s||∇φ||²)^(1/2)` on these strong fibers,
without claiming that the cofactor-weighted square is small.
For 0<τ<4 the angular identity and bounded radial kernel
give an O(1) vector price, not an inverse-β gain. Indeed
on t≤0 use the lower integral, on t≥0 the upper
integral with the bounded ratio `w_τ(z)/w_τ(t)≤e^8`.

The scalar `c_∥` is the true held-staple alignment
`n·I_a s_μ/2`. On summing the **full** force with
identical φ, the radial coefficient vanishes exactly,
`n·I_a s=0`, recovering ordinary one-link Haar force
integration. For a real plane contrast and distinct φ_μ it
generally does not vanish. Even on aligned weak staples it
can be first order in relative plaquette rotation (e.g. the
opposite μ,λ example of R177 when the full staple is real).
Thus the retained coefficient in (1), the derivative of the
actual cofactor, and their signed exterior integration must
still be estimated. Neither conditional positivity on the
original signed measure nor a physical A_t/H4 bound follows.
