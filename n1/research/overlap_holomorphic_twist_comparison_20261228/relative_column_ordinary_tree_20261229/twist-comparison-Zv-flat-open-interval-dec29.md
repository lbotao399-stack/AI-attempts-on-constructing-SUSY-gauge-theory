# Exact flat open-end composition on one smoothing plateau

Source: Spin history blob 74bd292239c35addb62e0774ca61a0914f78a452 §§2–4, Ends blob
3c27ff60b3809220492baf75556549295d15ff1b §§2–3.
This is an ordinary flat **open** row lemma, not yet the full
actual marked long-window estimate.

On consecutive levels t,…,s of fixed smoothing order m, use the
actual finer-history projections P_{r,N}, graph X_{r,N}. Write
R=a_s/a_t>1, a_s coarse. The interval alias multiplier is exactly
R^{-1/2}h_R(q)^m (centered lift and actual winding sign).
Indeed each adjacent multiplier is L^{-1/2}h_L^m, and
h_{uv}(q)=h_u(vq)h_v(q). Grouping actual aliases in Spin history
(2) gives X_{s,N}=S_{s,t}X_{t,N} S_{s,t}^* directly, without
replacing the finer history by an artificial constant-order start.

**Composition.** For a hole, Ends (5) sends a coarse occupied
z to t_l(z_+,X_l z_+) on every alias. This output is exactly in
the intermediate occupied graph, so the next hole applies to
its positive component t_l z_+, with no second projection
error. Iterate; phase/multiplier products telescope. The result
is precisely the direct interval end R^{-1/2}h_R(q)^m
(z_+,X_{t,N}(q) z_+). For a particle substitute the empty graph
(-X_l^* z_-,z_-), use its negative component and the reflected
formula. Extend by zero on unused coarse band; the initial
coarse projection suffices. Equalities proven at punctured
momenta extend by analytic continuity of full projected kernels
through p=0. AP and consistent flat seam holonomies are
periodizations in common lifted frame, with winding signs.
No empty/occupied interchange and no assumption on Gaussian
measure factorization.

**Uniform interval bounds.** Repeat Spin history §3 with L=R:
same uniform pole estimates for actual finer X_{t,N} and strip
at fixed J, same t_0 lower bound and same nonprincipal alias
majorant (7). Therefore for each i≤m-1, the direct interval
pointwise forward difference norm is ≤ C_J R^{-3/2-i}
with exponential weight on coarse displacement from fine
endpoint, and positive exponent fixed before R. Fine differences
insert (1+|l|)/R; absolute sum converges since m-i+1≥2.
This is a single interval bound C_J, not C_J^(number of layers).
After engineering spin scaling, ordinary sup-to-sup norm ≤C_J.
It also applies to a finite tensor product of open ends of fixed
degree k, costing C_J^k per uninterrupted interval. Polynomial
endpoint powers of bounded order follow by reducing exponential
weight.

**Consequence, conditional for curved regular open chains.**
On a long window of K steps, suppose each one-step actual
regular normalized end admits E_i=E_i^0+g_i E_i^1+R_i with
||E_i^1||≤x^{o(1)}, ||R_i||≤g_i² x^{o(1)} in a compatible
engineering-scaled sup row norm; all effects of varying
occupied endpoint projections must be included in E_i^1,R_i.
If ||g_i/g_q|| bounded and K=x^{o(1)}, expansion of product
into marked positions uses a flat interval of norm ≤C_J
between consecutive marks (and no per-unmarked-step loss).
The sum of all ≥2 first/second marks is bounded by
C_J((1+C_J a)^K−1−K C_J a)+O(K C_J² b exp(C_J K a)),
where a=max |g_i| ||E_i^1|| and b=max||R_i||.
Thus O(g_q² x^{o(1)})=o(g_q). No commutation of marks!
This is a quantitative opening for the separated ζ receiver.

BUT the original curved §4 bounds derivatives of a **single**
pair on its good domain, not this first-relative approximation
on actual sampled gauge/spin history. One must supply a common
regular gauge argument/linearization about reference, account
for centered covariance noise contractions (not just open
ends), moving projections, exceptional/forced sectors and
all retained microscopic source rows. Nor does this directly
establish convergence of the signed sum of first marks to the
ordinary one-vertex coefficient. The lemma is exact flat
and conditional perturbative transport only.

## Exact flat internal pair ledger

Use Rectangular blob 99ccc444c8cc938df7160bc6f07061d8c77ef898
(2),(5)–(7). For successive maps 1,2, the exterior substitution
itself is C_{S_2} C_{S_1}=C_{S_2 S_1}. Both sides have fixed
filled-plus bra and send each coarse plus creation/minus removal
to precisely (S_2 S_1)^* in the fine space; uniqueness in
Rectangular §1 proves equality on all exterior coordinates.
For compatible flat P,H graphs the output displacement vanishes
(Ends §2), and λ_total=λ_2 λ_1>0 by evaluating the occupied
coefficient. Thus comparison of the two-letter contraction
in Rectangular (7) yields exactly
    M_21 = M_1 + E_{h,1} M_2 E_{p,1}^* .
The reverse-ordered internal pair has complement 1-M_21
because E_{h,1} E_{p,1}^*=0 by H T=0.
Equivalently the same signed ordered pair expansion follows
directly from composing the two exact transfer identities:
unpaired fine letters produce coarse arguments E_p^* x and
E_h^* y; the next internal creation-removal contraction
is y^* E_h M_2 E_p^* x. Its coefficient is distinct from
the remaining ordered open pair (the output vacuum/read need
not vanish on the latter; compare operator words first).
All signs use the same original pair ordering.

For a chain the internal covariance is the sum of local
covariances with the two preceding open ends attached, exactly
M_{k…1}=Σ_i E_{h,<i} M_i E_{p,<i}^*; empty interval identity.
This is the flat finite ordered source ledger, not statistical
independence of occupied levels. On a varying compatible
sequence the same identity holds if the exact displaced output
ket (5) is the next incoming ket; no proof that arbitrary
stationary graph replacement preserves this condition.
For a pure flat plateau the prior lemma pays all uninterrupted
open factors at once. Hence a conditional fixed-roster
multi-mark estimate with paired terms can have one scale sum
for each internal pair; locality/separation and engineering
weights must be proved for that sum. It does not follow just
from a bound for long open ends.
