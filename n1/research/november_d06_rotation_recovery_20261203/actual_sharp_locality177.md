# R177: original positive sharp Wilson conditionals have a volume-free finite read

D06 Issue #300 / evidence PR #303; human operator Renko6626, native
ChatGPT Astra. Exact parent `66962ae526c6059d2af33d6ffc52535c3e95da7e`,
observed main `b6890d80f0ae15e2ecb77a7dd2d9c30a6d74a8b4`;
frozen D06 acceptance `496b64b7c802cf87e13431a8b22630ea45a352a2`.
Original single-adjoint Wilson–Majorana, spatial P/temporal AP as the
physical convention. The all-AP comparison is for the same **positive
sharp** lift and original bosonic Wilson action, not a new physical
seam or a substitute for the R160 actual held marked heat.
Inputs [R171 sharp rank](sharp_positive_link171.md) and
[R176](sharp_clipping_uv176.md). No change in route, grade or G register.

**Result.** On any held exterior, the *normalized conditional* of
the actual sharp clipped determinant on b variable links can be
approximated with multiplicative error exp(C b/(u R)) by a genuine
closed-walk density read only to range R at cutoff u. This includes
arbitrarily rough fields, arbitrarily many eigenvalues near u,
and simultaneous changes of all farther exterior links. Consequently
the AP/P and all-AP **sharp conditionals at the same exterior**
compare by exp(C b/(u N_min)); at growing u~a~N^-1/2 this is exp(O(ba)).
It does not compare the normalized **exterior marginal** or the
actual signed Pfaffian, and exact no-winding of scores is not assumed.

## 1. Size-independent trace error for local increments

For a fixed real mass profile in a bounded interval, H=γ5D is the
original Hermitian Wilson operator on site/color/spin variables with
the stated real seam. Uniformly ||H||≤L (one fixed L) by the stencil.
At u>0 put
```
 h_u(x)=log max(|x|,u);  log M_u(U)=(1/2) Tr h_u(H(U)).
```
The factor 1/2 is the true pair multiplicity; each singular value
s_i=|λ_i(H)| occurs twice in the charge-compatible formulation,
including exact zero. No singular inverse is used.

Changing one fundamental SU(2) link changes at most two oriented
matrix blocks. An SO(3) rotation has a fixed axis, hence the
difference of the two original adjoints has rank at most two;
multiplication by the fixed rank-two Wilson spin projector has rank
at most four. Embedding both blocks gives rank at most eight for
the difference of H; changes of b links therefore have rank at
most 8b, including same spatial/temporal period two folding.
The seam and γ5 do not increase it. Consequently the cumulative
**signed Hermitian eigenvalue count** N_H(x) differs between these
matrices by ≤8b for every real x. This follows by intersecting any
min-max subspace with the kernel of the difference; the count
claim holds with either open or closed threshold.

For an absolutely continuous scalar e on [-L,L], Stieltjes
integration by parts gives
```
 (1/2)|Tr e(H')-Tr e(H)|
 <= (rank(H'-H)/2) ∫_{-L}^L |e'(x)| dx.
```
Use e(x)=e(-L)+∫_{-L}^x e'(s)ds, interchange a finite sum,
and note that the constant and common matrix dimension cancel.
This is a local perturbation bound, not an approximation of the
global log partition per field or per volume.

## 2. Approximate the derivative in L1 rather than the log in sup norm

For 0<u≤L, almost everywhere h'_u(x)=g(x) where
`g(x)=1_{|x|>u}/x`, odd and bounded. The total variation on
[-L,L] is ≤4/u (sum of two jumps of size 1/u and the two monotone
tails). Its pullback `G(θ)=g(L cos θ)` is even and π-antiperiodic
on the circle, with circular variation ≤8/u, assigning either
consistent value on the zero-measure jump points.

For integer m≥2 let the **probability** convolution kernel be
proportional to
```
 J_m(θ) = (sin(mθ/2)/sin(θ/2))^4 .
```
It is the square of the unnormalized Fejér kernel and an even nonnegative
trigonometric polynomial of degree 2m−2. Its integral is
comparable to m³: use θ≲1/m for the lower bound, and
`J_m(θ)≤C min(m⁴,|θ|^-4)` on [-π,π] for the upper bound.
The same bound with |θ| in the integral is O(m²), so the normalized
first circular moment is O(1/m). The shift inequality
`||G(·−h)−G||_{L1(dθ)}≤TV(G)|h|` follows by Fubini with the
periodic distributional derivative (a finite signed measure).
Thus convolution differs from G in L1 by ≤C/(um).
Evenness and the π-antiperiodicity are preserved; the cosine
polynomial is a polynomial q_m(L cos θ) of degree ≤2m−2,
odd because only odd modes occur. Changing variable x=L cos θ
and using |dx|≤L|dθ| yields
```
 ∫_{-L}^L |g(x)−q_m(x)| dx ≤ C_L/(u m).
```
Let `p_m(x)=log u+∫_0^x q_m(t)dt`. It is an even polynomial
of degree ≤2m−2 (the highest odd mode is at most 2m−3).
No Taylor expansion across a hard cutoff or smoothing of the
gauge law has been assumed. Apply §1 to e=h_u−p_m:
```
 |[log M_u(U')−log M_u(U)]
  −(1/2)[Tr p_m(H(U'))−Tr p_m(H(U))]| ≤ C b/(u m).
```

## 3. Normalized conditionals and the exact original seam comparison

Write B for the finite set of active links (b=|B|), U=(x,y)
with held exterior y. Fix an arbitrary **single** reference assignment
x_0 to B. A trace of H^k is a sum over closed paths of at most k
nearest-neighbor hops or onsite factors. In the difference between
x and x_0 any term not using a changed B hop cancels literally.
Every remaining term stays within distance at most floor(k/2)+1
of some edited link endpoint, by going either way around the closed
circle. Thus the resulting polynomial increment reads only y within
distance m+1 of the collection of endpoints. The original bosonic
gauge action difference reads only the staple neighborhood and its
true Boltzmann weight stays in the comparison. This is also exact
on a finite torus, with graph distance to the active set, and for
any bounded held mass profile; nearby masses must be kept fixed
when comparing fields.

Let `p^sharp_y(dx)` be the normalized conditional on B in
the positive weight `e^(-S_g) M_u`, and `p^m_y(dx)` the
normalized conditional with the log M increment replaced by the
closed-walk polynomial increment. The difference of logs between any
two assignments x,x' is bounded by C b/(u m), not just between x and
one x_0. The two laws have the same product Haar and the same bosonic
factor. By the exact normalization their density ratio is in
`[exp(-C b/(u m)), exp(C b/(u m))]`, hence for any nonnegative held
source its integral compares with these factors and for bounded real or
complex source the difference in expectations is ≤C||F||∞ times
`min(1,b/(u m))`. The same comparisons, with a fixed constant for
the small-density perturbation, give an absolute bound
`C ||F||∞ ||G||∞ min(1,b/(u m))` on a changed connected
conditional covariance: expand its two means and its product mean.
More generally if two such conditional laws have ratio
r in exp(±d), then |E_new F−E_old F|≤(exp(d)−1) E_old|F−c|
for any fixed c. Centering both slots at the old law gives the exact
connected difference
`E_old[(r−1)F^cG^c]−E_old[(r−1)F^c]E_old[(r−1)G^c]`.
By Cauchy–Schwarz it costs at most
`[(exp(d)−1)+(exp(d)−1)²] sqrt(Var_old F Var_old G)`.
The same estimate holds for the convention with a conjugated slot.
The actual qpoly scalar insertions can be used if kept as the same
bounded functions of B and held data. When they differ due to
exterior/seam dependence, their literal mark changes must be added;
there is no conclusion just from taking source supports near B.

If two exteriors agree on this entire read neighborhood, the local
conditional p^m is identical and the two actual positive sharp
conditionals compare by exp(C b/(u m)). Thus a simultaneous edit of
arbitrarily many far-away held links has exactly this price;
a single exterior edit at distance R≳3 costs O(b/(u R)) with m≤R−2.
There is no summation or clustering assumption; the bound alone
is not summable over shells in four dimensions.

If `2m−2 < N_min` at the same given gauge field, **every**
closed path in p_m has zero winding, so each product of real seam
signs equals +1. The on-site γ5, mass, spin projectors and adjoint
transport are the same for the AP/P and all-AP Hermitian matrices.
Thus the polynomial reference `p^m_y` is exactly the same for
both seams, for either any fixed extent≥2 or growing tori. Pick
m comparable to N_min with 2m−2<N_min for N_min≥4. This proves the
exponent C b/(u N_min), uniformly in all exteriors. For small tori
one can use the constant polynomial m=1 with the same bound up to a
constant, or directly bound the trace increment. At the growing scale
u~a~N^-1/2 and N_min~N the single-link error is O(a), and a fixed
polylog-size block costs O(a polylog N) before source normalization.

Precisely **local normalized**: the estimates do not claim a
global sup-norm logweight comparison, transfer of the integrated
exterior marginal/covariance, an oriented conditional of the
true signed Pfaffian, H4, or the physical B_u. The residual
between regularized and exact sharp is controlled without any
assumption that the clipped volume free energy is small. The
analytic resolved smooth seam estimate of R171 is much stronger
in its own regime, but did not itself give this actual sharp
uniform finite read through crossings.

## 4. A finite-read first source insertion averaged over the actual moving sharp laws

Fix a held exterior y and a real cutoff interval
`I=[u0−Δ,u0+Δ]` with `0<Δ≤u0/2` and `u0+Δ≤L`.
Let `J=J(U)` be an actual Hermitian finite-read first variation
of H, frozen in the directional differential, independent of u on I.
Examples are the literal local mass or link source rows, including the
unchanged seam sign in any oriented hopping row. Let F≥0 be any
u-independent measurable source weight on this same fiber, e.g. the
absolute product of two actual bounded qpoly readers centered at a
fixed base law. No supremum of F or a uniform sup bound for J is
required: assume only the finite `E_(u0,y)[F||J||_1]` (trace norm).
All integrals below remain on this fixed exterior.

For each given field, for almost every u on I no eigenvalue is
exactly at either threshold. The true sharp first logarithmic
derivative there is `(1/2)Tr g_u(H)J`. It is a derivative of the
positive clipped product, not the signed orientation. Values at
the finitely many excluded radii per field do not affect the double
integral; the sharp laws at each u have a positive density
on the same Haar fiber, so Fubini applies.

The Jackson approximation has a local **pointwise** refinement.
If `||x|−u|>δ`, moving θ by |h|<δ/L cannot pass x through either
jump; the smooth-region Lipschitz constant is at most L/u² in θ.
Its remaining probability is `≤C min(1,(mδ)^−3)` by the
`|h|^-4` kernel envelope above with fixed L. The total bound is
```
 |g_u(x)−q_m,u(x)| ≤ C/(u²m) + (C/u) min(1,(mδ)^−3)
                    + (2/u) 1_{||x|−u|≤δ}.
```
The last term uses only `||g_u||∞, ||q_m,u||∞≤1/u`.
In the spectral basis of H, real diagonals of J are bounded in
absolute value by those of |J|; summing therefore gives
```
 u |∂_J log M_u − (1/2) Tr q_m,u(H) J|
 ≤ C ||J||_1 [(um)^−1 + min(1,(mδ)^−3)]
   + Tr |J| 1_{||H|−u|≤δ}.
```
The polynomial trace is the actual finite-read insertion with
J untouched, by the same closed-path argument. In particular
for an original one-link or one-site J, that term has
range O(m) about its support, and under a seam change with
`deg q_m+1<N_min` reads the same when J carries the original
seam on each directed hopping block. For another finite-read
insertion, include its actual rule and winding factors.

The shell term is dealt with by *averaging cutoffs*, not assuming
a probability estimate on eigenvalues of an exceptional field.
R171's paired count gives exactly at a fixed exterior
`d p^sharp_(u,y)/d p^sharp_(u0,y)≤exp(4b |log(u/u0)|)`;
integrate the oscillation of the sharp log-u score, which is
the paired count. This is bounded by exp(C bΔ/u0). Freeze the
measure only for the upper estimate with that factor. For each
given field and any eigenvalue, the radii placing it in the
above shell have Lebesgue measure at most 2δ. This yields
```
 (2Δ)^−1 ∫_I E_(u,y)[ F u |∂_J log M_u−(1/2)Tr q_m,u(H)J| ] du
 ≤ C exp(C bΔ/u0)
     [ (u0 m)^−1 + min(1,(mδ)^−3) + δ/Δ ]
     E_(u0,y)[ F ||J||_1 ].
```
All quantities use the real moving sharp conditionals on the
same exterior, not a frozen unconditional majorant. With
`mΔ≥1`, choose `δ=(Δ/m³)^(1/4)` to balance the last two
errors. For `Δ∼u0/(b+1)`, `m∼N`, `u0∼a∼N^-1/2`,
the bracket is `O(a + (a(b+1))^(3/4))` for fixed or polylog
b. The actual tag is small only after its displayed multiplier u;
no selected cutoff derivative or original signed covariance is
claimed. A higher fixed even power of the Dirichlet ratio gives
the same proof with any exponent `1−1/(2h)`, h≥2, instead of
3/4, and polynomial range O(hm): the normalized tail then has
power 2h−1. Constants may depend on h; h is not sent to infinity.

## 5. Direct held-collar mixing, without charging the exterior volume

Let the variable links be split into the finite active set B, its
collar C of read radius R, and any number of far links F_out.
Fix only the collar to a gauge assignment η and integrate *all*
B and F_out in the original positive sharp law. Write
`P_η(dx,dy)` for this conditional joint law and `P_η^B,P_η^out`
for its actual marginals. The reference `p^m_η` of §3 depends
on the fixed collar only, with m comparable to R. For every y,
`p^sharp_(η,y)` is within exp(±d) of this same reference,
`d=C b/(uR)`. The same is true of its y-average `P_η^B`
using the actual exterior marginal. Dividing these bounds proves
```
 exp(−2d) ≤ dP_η/d(P_η^B ⊗ P_η^out) ≤ exp(2d).
```
The ring of far variables may be macroscopic; none is counted in b.
For an inner test Φ and outer test Ψ supported on their respective
variables and the common collar, subtract their respective true
conditional means. Testing the density difference against the
centered product yields
```
 |Cov(Φ,Ψ | η)| ≤ (exp(2d)−1)
                  sqrt(Var(Φ | η) Var(Ψ | η)).
```
The bound can be truncated with ordinary Cauchy–Schwarz at 1.
Here each fixed-η variance is under the correct marginal, and no
sup norm is required. Also the conditional relative entropy to the
product is ≤min(2d,(exp(2d)−1)^2), since `log r≤r−1` and the
product expectation of r is exactly one. This removes the raw
direct conditional connection between the active and arbitrary
far variables as R grows at *fixed held collar*. On unconditioning,
the covariance of both collar-dependent means remains and can
dominate. In particular do not use this as the original signed
D06 retained-mean estimate or as a decay claim for physical
angular covariance on the full law.
