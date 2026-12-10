# R126 — exact double odd parity of the complete reverse mixed V; uniform clock envelope and literal shear spectral band

D06 **Issue #300 / PR #303**, original Wilson–Majorana only. Human Renko6626; native Dot root author's mathematical derivation, no Codex. Input PR `d6863d68586da9d0604deeb7cf992270c492806a`, live main `30547abd7e244914dc7db866fa854e93794b83bb`, frozen criterion `496b64b7c802cf87e13431a8b22630ea45a352a2`. Same cofinal admissible all-AP calendar, strict inner subpole, beta=4 log N, selected real mass or approved common average of per-mass centered readings. No route, score, credit or G change.

**Actual new supplier.** For the complete true spin-scalar reverse outer mixed V of R117/R125, with **both** chronological placements included, the R125 hard estimate extends to *every* native time bin (including zero, ties and arbitrarily shrinking soft bins), uniformly:
```
H_V(u,W) <= poly(beta) (W^3 + W N^(-gamma)),   all u,  c/N <= W <= 1,
gamma = 64 log(347/50) (5e-6) + 6(5e-6)^2.
```
Here H_V is still absolute L1 in the soft three-spatial-mode box, not the absolute value of its sum or a per-momentum estimate. Consequently a four-dimensional box with any temporal interval fraction O(U), U>=c/N, costs O(poly(beta) U (W^3+W N^-gamma)) inclusive of temporal zero. Also, the true separated-slab V shear positive **strict** DC spectral weight in h~W, integrated over the same spatial band, has upper O(poly(beta)(W^3+W N^-gamma)); equivalently its slab weight without the DC enhancement has upper O(poly(beta)(W^4+W^2 N^-gamma)). No transfer to the even scalar physical source, no closure on the full window, no improvement of the hard exponent 1+gamma to 3.

## 1. The actual chronological pair is time odd, even though an individual placement is not

Input: original R117 reverse117 (actual E14 stress stencil and its precise source bases), R118 literal_tail118 and outer118, R111 spectral_stress_candidate (physical OS rule), R125 fsum125 and its separate source review (3574ea0e2fa377bf45cc2790413b03ce811d15f9 / c9f51b134f513bcbf6eafbd3c82701797988a772). Let V_f=(T_s^dagger f-f T_s)/2 be spin scalar, with f real lower spatial bond multiplier anchored at ONE time t, and write H^dagger=P_tau^- T_tau^dagger+P_tau^+ T_tau. The literal Grassmann coefficient of the two outer mixed placements is
```
J={V_f, gamma_tau H^dagger}/4 .
```
Neither term of the anticommutator is treated as an independent physical complete time-odd mark. The chronology in R117 (2),(3),(4) and R118 is fixed. V_f is charge-skew and anti-gamma5-Hermitian; H^dagger is charge-selfadjoint, commutes gamma_tau and gamma5 H^dagger gamma5=H. Thus gamma_tau H^dagger is charge-skew and anti-gamma5-Hermitian, and J^sharp=J, J^dagger=gamma5 J gamma5. R111 therefore gives the exact Majorana anti-linear OS order reversal of Q(J)=chi^T C J chi/2 as the geometric Pin action on the matrix J. The reversal minus sign on ordered generators is included, not an ordinary similarity on arbitrary noncompatible sources.

The spatial reflection s about the bond center is R125. For the **time** reflection about the anchored integer site t on the AP cover, reverse time forward/backward shifts and invert/reface temporal links, while purely spatial shifts map to their reflected fields in the same spatial direction. Conjugate spin by gamma5 gamma_tau: gamma_tau changes sign and P_tau^+ and P_tau^- exchange. The two simultaneous flips give exactly
```
T_tau <-> T_tau^dagger,  P_tau^+ <-> P_tau^-,
H^dagger -> H^dagger,  gamma_tau H^dagger -> -gamma_tau H^dagger,
V_f -> V_(f^R).
```
On the reflected site-centered anchor f^R=f. Hence the **complete** original mixed V transforms with minus under time reflection. Reflecting the upper adjacent pair (t,t+1) lands on the lower (t-1,t); projection and transport factors are exchanged, leaving the *earlier psi, later bar* orientation, with the proper OS reorder/sign. In particular it is NOT an equality between two separate native chronological midpoint operators at identical origins, and does not repair the inverse-electric obstruction of R124. AP spin sections descend from the common cover with both seam signs included. The real site-centered and spatial bond-centered reflection involutions commute on even marks (the central spin sign squares). The complete original source and all its true translations already have this double oddness without altering any coefficient or using an equivariant tie-break.

## 2. From a hard band to the full grid, including u=0

Apply R117/118 original real compatible gauge representative and summable direct Wick/contact row to this **literal** bounded, fixed-stencil V. At every native (u,p), F=H+M>=0 for the real self symbol H and a single nonnegative M=poly(beta) independent of momenta: original signed expectation differs from the positive bounded Wick-representative covariance by a four-dimensional absolute row poly(beta)+sp (fixed degrees, finite support, true coincident and adjacent terms). This is the same positive-shift fact used in R125; here we do not require the shift to be tiny. The sum over the soft spatial cube of M costs O(poly(beta)W^3). Work with the real cosine/sine pairs as usual; no momentumwise positivity of the signed law is assumed.

In the time transfer, the literal complete odd local mark can be enclosed by symmetric cuts around the **site** t, e.g. any fixed odd clock width d large enough to contain t-1,t,t+1 and the temporal hops. The exact padded slab S*=-S follows from section 1 and the actual source transfer theorem (R111). At separation d<=n<=N-d its real p-paired self coefficient is
```
C(n,p)=- Tr[X^(N-n-d) S* X^(n-d) S]/Tr X^N <=0 .
```
The connected version has the same sign; true odd real mean zero, or center by the empty slab as in R111. No inner charged Gauss projector, no new divided Pfaffian, no assumption of sign at overlapping clocks. This applies at finite N to the actual physical positive all-AP transfer, not to the compressed gauge marginal. M changes only the temporal coefficient at n=0. By R112's negative-separated-coefficients lemma (also independently audited in R125), at each p
```
F(u,p) <= C_d A(p),   A(p) = (1/N) sum_v F(v,p),
C_d = 2(2d-1).
```
Now choose a FIXED small temporal neighborhood L={|u|<u0} on the native cyclic grid. Pick u0>0 so that its relative count f_L<=1/(2 C_d) for all sufficiently large N, e.g. u0=pi/(8 C_d) and allow the O(1/N) grid error. Its complement is at z(u)>=2-2cos(u0)>0, a genuine fixed hard region where R125 already holds uniformly. Because F>=0, summing the envelope only over L yields
```
A(p) <= (1/N) sum_(v notin L) F(v,p) + f_L C_d A(p),
A(p) <= 2 (1/N) sum_(v notin L) F(v,p).
```
This is the key extra direction of the finite-circle bound (first control the mean from its hard subset, then the entire symbol from the mean). There is no N penalty or inverse transfer. Integrate p restricted to the original |p|<=C W, using F<=|H|+M and +M in |H|<=F+M. R125's **complete** original hard V bound now pays all temporal bins. No source split, reduction, or reflection-conjugated midpoint approximation is necessary in this step; thus no unsuppressed innovation shift is incorrectly paid using only one spatial width. For any temporal set of O(N U) bins, normalized temporal summation of the same uniform bound gives the claimed box estimate. At joint W~N^-1/2 the old unresolved W N^-gamma term still dominates W^3; at minimum W~1/N it remains exponent 1+gamma. The novelty is extension through soft temporal and tie bins rather than a new power at a hard bin. The even τ-parity channels do not satisfy this inference.

## 3. Contact-cleared true strict-V band (not the scalar mass)

Use the native skew site-centered slab S in section 2; R111's two-arc representation at separated n has
```
-C(n,p) = integral_[0,1] (q^(n-d)+q^(N-n-d)) dw_p(q),  dw_p>=0 .
```
Here the same p-paired real profiles, positive physical denominator, centered per mass, both arcs and possible tied branch. For fixed d choose m>d+4 hard interpolation nodes Z_l=z(u_l) in a fixed compact interval inside (0,4), genuinely distinct native bins for sufficiently large N, and uniformly separated from each other. Let I interpolate degree<m in z; select actual nonzero soft v and 2v with v~W, x=z(v), y=z(2v)>x, x,y smaller than the hard nodes. Write L H=(H(x)-I H(x))-(H(y)-I H(y)). This is the exact R111 protected kernel for V, not the scalar or full tensor. For |n|<d the clock coefficient cos(nu) is reproduced by I. The q=0 endpoint disappears; the ties vanish at all specified nonzero bins after the same contact clearing. Extending the individual q kernels algebraically (not asserting the weighted measure q^-d finite at q=0) gives
```
-L H = integral_(0,1) q^(-d-1) (1-q^N)(1-q^2)
        [Phi_s(x)-Phi_s(y)] dw_p(q),
s=(1-q)^2/q,
Phi_s(z) = prod_l ((Z_l-z)/(s+Z_l)) / (s+z).
```
The integrand is nonnegative, and on q=e^-h with c1 W<=h<=C1 W one has s~W^2, y/x→4, s(Phi_s(x)-Phi_s(y))≥c>0 cofinally (constants depend on bands and nodes). Consequently the original strict slab DC spectral budget
```
D_V(p;W) = integral_{h in [c1 W,C1 W]}
    q^(-d) (1-q^N)(1+q)/(1-q) dw_p(q)
```
is bounded by a fixed constant times -L H. All quantities are genuine physical transfer weights before any compact-source positivity approximation, and the kernel denominator is never normalized within one electric sector. On the full allowed soft spatial set, the absolute costs of H at x,y and at every hard Z_l are bounded by section 2 or R125. The bounded hard Lagrange coefficients suffice; indeed the interpolation difference carries a separate O(W²) price, though the soft H terms need the full bound. Thus
```
N^-3 sum_{|p|<=C W} D_V(p;W)
 <= poly(beta)(W^3+W N^-gamma).
```
For h~W and NW>=c, (1-q^N)>=1-exp(-c*c1)>0, q^-d>=1, and 1-q<=h≤C1 W, so DC factor >=c/W. Thus the raw w_p restricted band has the additionally stated W factor. This also works for fixed physical box where N W~constant (nonzero native v chosen), and joint calendars, provided W→0. It does not imply D_V is small pointwise or at continuum-normalized spatial measure without the original physical W^-3 price. R111's full stress Ward lock requires the actual full shear and cross terms; V is just one literal component. No conclusion for scalar q, mass tuning, D10, or general Spin(4). In particular even-source soft bands are not controlled by the hard-to-soft lemma above.

## 4. Direct stronger low-gap and tie budget (reviewer supplement)

The independent reviewer observed the stronger consequence of the same genuine negative separated sum. In the notation above, `S_-(p)=-Σ_{n=d}^{N-d} C(n,p) ≤ (2d-1) A(p)` because F(0,p)≥0 and the at most 2d−1 near coefficients have |f_n|≤A(p). Put K=N−2d+1. Then `S_-=2∫ Σ_{j=0}^{K−1} q^j dw_p`, including q=1 ties with the two-arc halved convention. The independent author/reviewer derives low native DC, cumulative raw weight down to h=0, tie and long-time decay bounds without the interpolation, in clock_review126.md and the accompanying supplement; those strengthen section 3 rather than needing any replacement of the signed transfer. In particular previously unpriced ultraslow and tied V weight can be bounded at the same partial spatial budget; this is still not the even mass-scalar band or the target 3 powers.

## 5. Verification

Strict finite Lean in Clock126.lean captures algebraic anticommutator under the simultaneous time projector/shift flip, hard-subset absorption and upper for every bin, contact shift, raw band price and two-width multiplication. The author exact script verifies actual AP/color site-centered time reflection and both Grassmann chronological placements, finite shifted skew spectral traces including tied cases and genuine soft/hard grid, and exact polynomial interpolation and DC guards. Final native Lean 4.36 strict replay: all eight declarations passed with standard axioms or fewer; final exact Python passed 80 AP/color simultaneous reversal/order cases, four full Majorana C/OS matrix cases, 32 finite thermal hard absorption guards (ties included), and 27 strict-band/DC interpolation guards. These checks support finite algebra; the physical proof uses previous independently reviewed actual source and transfer inputs and requires independent mathematical/source review of the new application.
