# R132: summed gauge-invariant active-strip Fisher response with no spatial-area or coloring price

D06 Issue #300 / evidence PR #303, original Wilson–Majorana; owner Renko6626,
native Dot Astra strip lane (not Codex). Input PR head
7fd7faa32a628a5b95cb378f9ede2b83860b1867, frozen acceptance
496b64b7c802cf87e13431a8b22630ea45a352a2. Same homogeneous strict subpole
even all-AP beta=4 log N, W~a, W>=c/N, selected mass or observed-mass
centered average. No score, G, tuned trajectory, D10 or D06 closure.

**Result.** There is a dimension-free actual lower test for the normalized
source-facing strip loss in terms of the simultaneous *local scalar connected
tangent responses* of the complete physical mass mark. It uses the ungated
compact law and its genuine normalized inner source marginal. The lower
price for the complete squared sum of responses is only C d, d~beta³
log beta, independent of the strip area and the overlap count of compressed
fermion reads. No independence of the responses, rank-cut across N³ sites,
uniform positive Hessian, or group gauge fixing is needed. This is stronger
than testing one finite re-pairing, but is a sufficient estimate to be paid,
not a proved physical lower response. The exact same-law quotient
compression error is small also for this entire response vector.

## 1. Actual law, source and observations

Pinned inputs:

- R78 `compressed_gibbs_heatbath.md` 69cec95f49d52927e6a12e564e7cd27e2de68d43 §§1–2
  (complete compact positive polynomial log-action and its real derivative).
- R87 `actual_scalar_source_entropy.md` ef917c7b875f30f4472b435d31505faea48424c1
  §4 Eq.(5)–(6) (polar/divided-difference trace Hessian and direct extensive MGF).
- R127 `soft127.md` 8befc7180a636b7208879086355386cc75bf18de
  (actual four-run scalar F, two mirror strips, physical W³ test).
- R130 `soft_response130.md` 166c4df2f8e82e7e1467b40d68e73bdcf364ef2f
  (doubled-midpoint inner source-facing rosters, exact Markov separation).
- R131 `soft_strip_quotient131.md` ee6192af574ff36153a6149be9fdf55751875626
  (ungated raw strip energies and local center syndrome error).
- R131 `soft_stratified131.md` 8bc1b281ea2124c2008916a222205a0f822f16e2
  (true reduced adjoint channel, no reduced Markov assertion).

All identities below concern the original positive, **ungated** finite-read
representative
```
 μ_r(dU) ∝ exp(L(U)) ∏_e dHaar(U_e),
 L = −β E_W + F_r(D(U)),   F_r=(1/4)Tr L_{d,r}(D†D).
```
It is smooth and strictly positive on the full product SU(2) manifold,
and the actual signed source comparison at the level of the original
separated packet is already paid by R130/131. We neither condition a
signed law nor differentiate a hard gate.

Take any adjacent distinct raw thin paired rosters B=Y_j and C=Y_{j+1}
in the actual R130 doubled-midpoint chain, not the old inert central band.
Keep the observed mass in every sigma-field (omit at a selected mass).
Use the actual four-run F, independent of both held rosters because
all its complete read supports are in the inner unheld arc. Let
f=E[F|B,m], g=E[F|C,m], e=E|f|². Exact raw separation gives
P_C f=g and the actual layer loss L_B=e−||g||²=||f−g||².
For complex F use R127's complete sine/cosine pair, or work separately on
its real and imaginary parts. All expectations are in the original
positive law, integrating over the selected/admitted observed-mass
experiment before normalizing by e. At e=0 no normalized ratio is needed.

## 2. Uniform absolute geodesic Hessian of the genuine compressed action

Use the SU(2) unit-quaternion bi-invariant metric (imaginary quaternion
has its ordinary Euclidean norm; equivalently scale the T_a=-i sigma_a/2
convention by a fixed factor). Let A=(A_e) be arbitrary tangent data in
left exponential coordinates, U_e(t)=exp(t A_e) U_e. Write
S=Σ_e |A_e|². This is a product Riemannian geodesic; its coefficients can
be chosen at the given field to test the bilinear Hessian tensor.

On the original nearest-neighbor Wilson stencil D=m+W+K_D, each
positive stored edge contributes exactly its forward and reverse spin–
color hopping block, containing rank-two spin projector and its adjoint
SO(3) transport. AP seam signs are ±1 and fixed. Distinct edge blocks
have distinct ordered site pairs for cofinal N>2. Under the stated
geodesic each transport derivative has adjoint generator
2[A_e]_cross times an orthogonal matrix, and its reverse analog has the
opposite generator with transported axes. Its first derivative has
Frobenius norm squared 8|A_e|², and the second derivative has nuclear
norm 8|A_e|² before spin multiplicity. Thus
```
 ||D'||_HS² ≤ C S,     ||D''||_1 ≤ C S.                    (1)
```
For the second, sum two endpoint block nuclear norms for each stored
edge, using the triangle inequality for the entire matrix; no assumption
about disjoint singular spaces is made. The exact native projector
normalization gives 32S for each upper bound in this metric. Any fixed
original hopping normalization is absorbed in C. The Wilson gauge
Hessian is bounded absolutely by Cβ S: a four-edge plaquette's half-trace
second derivative is at most (Σ_{e in p}|A_e|)², with each edge in six
complete faces, including seams.

Let Q=D†D and B_D>||D|| have the fixed R78 slack on all fields. First
consider the monotone polynomial L_d(Q), set g_d=L_d'. R87 §4 proves
```
0≤g_d(x)≤min(d/B_D²,1/x),
(x+y)|g_d^[1](x,y)|≤C d/B_D²
```
for all x,y in [0,B_D²] including repetitions and zero. For complex
square D use a unitary extension of its polar factor; |G_d D†|_op,
where G_d=g_d(Q), is bounded by sqrt(d)/B_D. In the Q eigenbasis write
D=U sqrt Q, M=U†D'. Then
```
 Q'_(ij)=sqrt(x_i) M_(ij) + sqrt(x_j) conjugate(M_(ji)),
 Q''=2 D'†D' + D''†D + D†D''.
```
The exact polynomial trace derivative formula, hence valid at collisions,
gives
```
 (Tr L_d(Q))'' = Tr G_d Q'' + Σ_(ij) g_d^[1](x_i,x_j)|Q'_(ij)|².
```
The terms with D'†D' and Q' are bounded by C d |D'|_HS² by
R87's polar Cauchy argument. The two genuinely nonlinear geodesic
terms with D'' cost at most C sqrt(d) |D''|_1, by trace-norm/op-norm
duality, not a product with the full-volume D norm. Equation (1)
thus bounds the absolute second derivative by C d S.

Finally, the entire trace difference F_r−(1/4)Tr L_d(Q) has pointwise
uniform sup <=eps_N=O(N⁴ H_d e^(−r²/d)), superpolynomial for R78's
common calendar. Along the above geodesic, its frequencies are
bounded by 4d max_e|A_e|, since the adjoint transport has frequencies
0,±2|A_e| and Q is quadratic in hops. To see a uniform second derivative
bound for potentially incommensurate speeds, approximate all nonzero
lengths |A_e| by rational lengths, retaining each axis. On a finite
common period after rescaling t, apply ordinary trigonometric Bernstein
twice; the period cancels in the second-derivative bound
C d² max|A_e|² eps_N. Pass to the original directions by continuity
of the polynomial geodesic two-jet. Equivalently the one-period Laurent
polynomial Cauchy estimate gives the same constant. This is a
bound along the **whole real group path**, not a uniform holomorphic
tube for an inverse or a derivative of an absolute determinant.
With max|A_e|²≤S, the remainder is superpoly S.

Combining all parts, since d≫β,
```
 |Hess L(U)[A,A]| ≤ C d Σ_e |A_e|²     on every actual U.    (2)
```
The bound is two-sided *absolute magnitude*, not uniformly convex
action. It uses no typical-field assumption or exceptional event,
which is important when conditioning the entire exterior. It remains
valid on a submanifold with arbitrary selected link coordinates fixed
(the product induced metric has zero second fundamental form).
R83 previously paid annealed actual source gradients and raw star
Fisher; R93 paid action-score Bochner moments. The novelty here is
a full all-field, all-direction operator Hessian bound with conditional
Fisher application to the **source-facing marginal score**.

## 3. Gauge-scalar test fields and a conditional, uncolored Fisher estimate

For each selected genuine active edge e∈B choose a complete elementary
plaquette p(e) contained in B and reading e. Such choices exist for
spatial links in full slices (use a spatial face); for a temporal link
use any full internal face when available. Thin-roster dangling
whisker links with no complete face may simply be omitted. No assertion
that every raw tested coordinate has nontrivial response. Define the
smooth partial gradient field supported in the single stored link e:
```
 P_e(U)=1−(1/3)Tr Ad(U_{p(e)}),       V_e=∇_e P_e .
```
(The notation P_e here is a local adjoint plaquette potential, not a
conditional expectation.) It is invariant under raw center flips and
site gauges; its gradient transforms covariantly. Both |V_e| and
its first derivatives in a fixed number of retained links have
bounded absolute constants. A fixed finite list of such potentials
per edge is also allowed, with constants depending on this list.
They may include any fixed-degree intrinsic loops of uniformly
bounded length. This avoids the artificial exact vanishing of
uncontracted colored link scores under local gauge averaging.

Define the actual full-law scalar weighted divergence
```
 s_e = div V_e + V_e L .
```
Take any deterministic subset A of the test roster B, freeze all
raw fields outside A (call the resulting observation O_A; in
particular O_A contains C and the observed mass), or freeze only C
and keep all B test edges free. More generally any fixed frozen
raw roster disjoint from A and containing C is allowed.
Each conditional distribution of the remaining variables is literally
exp(L) divided by its positive conditional normalizer times product
Haar. All divergences below act on the free stored SU(2) factors
where the vector field is supported, with other coordinates fixed.
No claim that these free variables are independently distributed.

For arbitrary real coefficients (a_e) fixed conditional on the chosen
observation O, put V_a=Σ_{e∈A} a_e V_e and s_a=Σ a_e s_e.
The bounded local differential support and distinct output components
give **pointwise**
```
 |V_a|² + ||∇V_a||_HS² ≤ C Σ_e a_e² .                    (3)
```
Overlapping input link supports do not increase the sum of squares:
the output component e has derivatives in at most four links, and the
Hilbert–Schmidt sum separates output components. With finitely many
potentials per edge use finite Cauchy within each output component.
This is what avoids a coloring cost by the long compressed read.

Integration by parts on the compact free-link manifold (no boundary)
gives E[s_e|O]=0 and E[V_e h|O]=−E[h s_e|O].
The smooth weighted-divergence identity for arbitrary vector field V
on that manifold is
```
 E[(div V + V L)²|O]
 = E[ tr((∇V)²) + Ric(V,V) − Hess L(V,V) | O ].           (4)
```
For clarity, integrate −V(div V+VL), then commute
∇_i∇_j V^j=∇_j∇_i V^j−Ric_(ik)V^k. The integration by parts
of the first term produces ∇_j V^i ∇_i V^j and
V^i(∇_j L)∇_i V^j; the latter cancels precisely the derivative
of V in the VL term. Ric denotes the product SU(2) Ricci tensor,
bounded by a fixed constant in operator norm. The trace term can
have either sign and is bounded above by ||∇V||²_HS. Equation (4)
is the vector-field version of integrated weighted Bochner, not
a claim of spectral gap or log concavity.

Apply (2),(3) in (4). Uniform in each frozen history,
```
 E[(Σ_e a_e s_e)²|O] ≤ C d Σ_e a_e² .                   (5)
```
Thus the conditional Gram matrix of the entire real local scalar
score list satisfies 0≤G_O≤Cd I. It is not asserted diagonal:
the conditional forces can be correlated over the full strip.
For complex deterministic coefficients split real and imaginary;
the same operator bound holds. Equation (5) also holds when O
contains just a coarser measurable function of C (condition by
tower), not when O contains arbitrary discontinuous functions of
the differentiated free links.

## 4. Actual connected source test and quantitative layer budget

With f=P_B F as in §1, the positive, smooth marginal numerator and
denominator imply f smooth at every raw B; differentiate its finite
inner integration. Since F is independent of all B links, V_e is
B-measurable by the complete face choice, and the exterior factors
cancel in the normalized inner law, one obtains the exact formula
```
 V_e f(B) = E[(F−f(B)) V_e L | B,m] .                     (6)
```
This is the original full log action derivative, including the
complete compressed Majorana trace; not the derivative of the
unnormalized numerator, not merely the gauge local term. The
conditional scalar derivative is a genuine response of the actual
propagated physical mass source.

For any of the frozen observations O above, because it contains C,
total variance and conditional Cauchy applied to (5) give
```
 L_B ≥ E Var(f|O)
     ≥ (Cd)^−1 E Σ_{e∈A} |E[f s_e|O]|²
     = (Cd)^−1 E Σ_{e∈A} |E[V_e f|O]|² .                 (7)
```
Here conditional covariance uses real centered s_e,
so subtract E[f|O] first and take the dual vector supremum over
unit Euclidean coefficients. This proof works even if some Gram
directions vanish; no inverse of a rare covariance matrix or rare
winding sector is used. For complex score take squared modulus,
equivalently sum the real/imag inequalities. Eq.(7) is an actual
lower price for a complete sum, with no N³ loss from using many
physical local derivatives.

There are stronger variants than always taking O=C: for a fixed
finite partition A_1,...,A_K of the chosen active edge roster, use
O_i fixing all raw variables except A_i. Taking the maximum bound
in (7), which is at least their average, yields
```
 L_B ≥ (C d K)^−1 Σ_i E Σ_{e∈A_i}
             |E[V_e f|O_i]|².                            (8)
```
K can be a fixed local geometric color count if desired (e.g.
ensure no chosen p(e) reads another free edge in the same class);
no independence of the full compressed law is asserted or needed.
This observation-rich test detects derivatives even when their C-only
conditional averages cancel. Conversely an actual positive result
requires proving a response lower in one of these tests; we have
not shown it from the fieldwise Hessian upper bound.

Let J_j be the RHS response squared sum before dividing by C d
(or C d K) of any such fixed choice of observations at layer j.
Equations (7),(8) and the exact R130 chain imply
```
 Σ_j J_j/e_j ≤ C d K Σ_j (e_j−e_(j+1))/e_j
             ≤ C d K log(e_0/e_last) .                  (9)
```
Under physical band survival e_last≥cW² and e_0≤polyβ for the
actual selected/observed-mass experiment, the right side is
O(d K log(1/W)). On most layers this forces
J_j/e_j ≤ C d K W H log(1/W), where H=O(β²logβ).
A lower J_j/e_j≥W^(1−eta) for fixed eta>0 on a positive fraction
of actual active layers suffices to pay the physical W³ band,
since d,K,H are at most polyβ (or require the true displayed
denominator if growing K). This is a different practical
target from a whole-area orientation swap or its exponentially
priced rank cut. It tests integrated conditional local-scalar
tangent response of the exact source, not rearrangement count
or the gauge force magnitude alone.

## 5. Same-law adjoint-quotient response is robust for the entire sum

The R131 true local syndrome reduction `fhat=P_(X,w,m)f` obeys
E|f−fhat|² ≤ E_j ≤ polyβ D N^−3.8653125, with D thin-strip
width; it need not be smooth in the raw coordinates because the
Borel winding rule is allowed. Do **not** differentiate fhat.

Instead use the measurable full response
R_e(f;O)=E[f s_e|O]. By (5) the conditional linear map satisfies
```
 E Σ_e |R_e(f;O)−R_e(fhat;O)|² ≤ C d E_j .               (10)
```
After dividing by Cd this is the same paid quotient energy for
the entire sum, not one error per edge. For K partitioned
observations average the analogous bound (the factor K cancels).
It also holds for coarser O=(X_C,w_C,m) obtained from raw C.
Indeed for the raw f, E[f s_e|O]=E[E[f s_e|C,m]|O], so
its coarse-observation response is bounded by the true raw layer
price by Jensen. The conditional score Gram (5) transfers to this
O by tower. Its scalar reduced version
`shat_e=E[s_e|X_B,w_B,X_C,w_C,m]` has conditional mean zero
on O and the same Gram upper bound by conditional Jensen, and
E[fhat shat_e|O]=E[fhat s_e|O]. Thus this response can be
represented as a test on the true reduced two-strip joint law,
without a reduced Markov assumption and without differentiating
the discrete winding labels.

At physical survival normalization by e_j≥cW² and summation over
O(1/(WH)) layers, (10) gives an aggregate squared square-root error
for the rescaled response norm /sqrt(Cd e_j) at most
```
 polyβ W^(-3) N^−3.8653125 ≤ polyβ N^−0.8653125 = o(1).
```
Normalizing by ||fhat||² instead costs another same-order term,
by its orthogonal projection energy defect and bound (5).
The raw rescaled response vector squared sum is at most
O(log(1/W)) by (9), hence the difference in total sums after
quotient is o(1) by vector triangle inequality. No gate transfer,
rare stratum denominator, or assertion that a general
observation-refined loss telescopes.

**Remaining actual obstacle.** Neither (6) nor (7) estimates the
connected response from below at the physical W scale. Gauge-invariant
test vectors avoid the elementary independent-color zero mean, but
there can still be true connected cancellations or modes insensitive
to the chosen local potentials. Coarse signed angular/H3 decay, the
full source mixing and tuned D10 Spin(4) hierarchy remain unpaid.
Do not conclude physical W³ band closure from positive local Fisher
or an all-field Hessian bound; no route-level obstruction is claimed.
The finite Lean checks are the conditional Gram dual algebra and
quotient error budgeting; the vector-field calculus, native
operator Hessian and continuum scope are analytical, not claimed
formally proved end to end.

**Execution receipt (native Dot).** Strict Lean 4.36 mathlib
`lake env lean -t0 -DwarningAsError=true SoftFisher132.lean` returned
0; all three declarations `weightedGramDual` (arbitrary finite
non-diagonal operator Gram), `centerPairing`, and `responseError`
use only propext, Classical.choice and Quot.sound, no sorryAx.
The first umbrella Mathlib import was unavailable in this cached
audit build; replaced with specific modules; a redundant tactic
was then removed before strict success. Exact replay
`python -I -B verify_soft_fisher132.py` returned 0: six immutable
pins, 4096 exact gauge/center/face-gradient cases, 6936 original
AP nearest-neighbor spin/adjoint and simultaneous geodesic jet
checks (four 4×3³ small-degree native stencil fixtures, exact integer
realification and checked int64 accumulation), and 384 non-diagonal
finite conditional Gram/centering/response-error checks.
The finite mixed-parity shapes diagnose the literal stencil only;
the analytical estimates keep the original admitted even calendar.
