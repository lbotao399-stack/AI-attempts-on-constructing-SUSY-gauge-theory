# C15 much stronger native negative-mass certificate, still not tuned

Same original N6→2 AP first lift, true fixed-output V and all native
labels, β_W=8 and independent z=log2 as in
c15_w5_native_saturated_denominator_bound.md
adf443cfedcf90e5bf8d3aab794caba6c4934804c8472511ce9761f399a93548.
Source: canonical recovery n1/research/october_recovery_20261125/15_majorana_block.md
17afe8b9a789252b287ff4faab11af546ad16052 §§1.3–1.4 Q1
(literal centered cell paths), Q4/Q5 131–170 (lifted accretive
and signed saturation). No E07 or physical tuned mass transfer.

Write m=−a, 0≤a≤1/324, γ=1/54. Original lifted ||T_f^-1||≤
1/(γ−a)≤324/5<65. Let μ be the normalized positive actual
original fixed-V lifted measure, and P0 the real retained
Pf saturation factor, so the intended signed partition in
lifted units is E_μ P0.

**Avoid the former rank-48 link bound.** For each of 216
spatial columns choose its actual positive temporal fine link
from x0=1 to x0=2. This crosses between centered cells with
time centers 0 and 3. The original centered all-shortest Q
uses only paths INSIDE a single centered cell, so changing
this edge does not change Q AT ALL. The two Wilson directed
hops each have spin projector rank 2. Difference of two
actual Ad(SU2) rotations has color rank at most 2 because
their relative SO(3) rotation fixes an axis. Thus the total
supported rank of δT_f is ≤8, and operator norm ≤2 (the
two terms map disjoint input to disjoint output endpoints).
The positively oriented lifted Pf ratio after changing the
single link is at most (1+2·65)^(8/2)=131^4, not 325^24.
In the actual this-link conditional density the six touched
Wilson plaquettes cost at most e^96<2^144 (log2>2/3).
Complete native summed K ratio still ≤2^128 by actual
fixed-output positivity and all-tag normalization, not
an extra local independence assumption on K. Consequently
the genuine normalized conditional density of this link
against Haar lies in [1/C,C] where
  C=2^(144+128) 131^4.
This is valid after integrating any subset of other columns'
links as well by conditioning/tower, not a joint product law.

**Improve positive mass: only constrain temporal windings.**
For each column condition that |τ(H_x)|≥1/2; no fine
spatial links or full product cube constrained. Given
all other links the temporal winding H_x is a Haar
translate/inverse of that chosen temporal link. Uniform
Haar scalar density (2/π)sqrt(1−t²) on [-1,1] gives
Haar probability at least 1/8 (take both |t|∈[1/2,3/4]
intervals and density >1/4). Hence the original tilted
conditional probability is ≥1/(8 C) on every column
given any prior revealed column constraints, since
different columns' temporal windings depend on disjoint
temporal links. Exact sequential conditioning yields
  μ(all 216 windings good)≥(8C)^−216=:B.
The earlier temporal AP spectral identity gives adjoint
max θ≤2π/3 and min(1−Re T0)≥1−cos(π/18)≥1/162.
For a≤1/324, original D_W(m) is strictly accretive
with gap ≥1/324 on this real event. Original Pf is
positive by mass continuation (all larger masses are
accretive too), and Q5's D' inverse identity gives
  P0≥325^−96 >0 on this event.
At a=0, this alone improves the strict positive native
denominator to B 325^-96, no full small-link cube.

**Improve negative cost: do not pay worst Pf on all bad fields.**
For a>0, P0<0 still requires an actual AP winding
|τ(H_x)|≤12 sqrt(a) for some column (original negative
spectral event). Applying the same better link condition
gives μ(P0<0)≤min(1, 5184 C sqrt(a)).
Moreover for EVERY fixed fine U with P0(−a)<0, there
exists 0≤t<a with P0(−t)=0 by positivity at m=0 or
positive mass continuation. The retained C_c D' is
skew; at that point D' has nullity at least TWO.
Resolvent difference along the original lifted mass path
gives
  ||D'(−a)−D'(−t)||≤65² (a−t)≤4225 a.
Thus the two smallest retained singular values at −a
are each ≤4225 a, without a Kramers assumption. On the
whole born interval 0≤a≤1/4225 the prior accretive
comparison gives ||D'||≤1+4225 a≤2. The actual retained
Pf absolute value therefore obeys on its negative locus
  |P0|≤4225 a·2^95
(product of singular values under square root, two
paid explicitly). Combined true measure estimate:
  E_μ P0 ≥ B·325^−96 − 5184 C·4225·2^95 a^(3/2).
Zero crossings and normalizer use the same native body.

The verifier determines a simple exact dyadic sufficient
radius 2^-k, and pays a strict denominator lower bound
B·325^-96/2 there; signs extend pointwise in fixed V.
At numerical parameters of order 1/2592 (if some unrelated
protocol mentions that mass), these bounds say nothing.
This near-zero radius is enormously improved over the
former >922k-bit denominator but still far below
operational significance: the event payment demands
actual sharper column-pressure/Jordan data to approach
a true tuned stage. We do not assume independent columns,
sample moments, a signed exponential improvement, or
any new numerical negative fraction. No GPU/Git/samples.

