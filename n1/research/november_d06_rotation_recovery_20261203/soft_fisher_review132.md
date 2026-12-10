# Independent R132 source audit — full active-strip scalar Fisher response

D06 Issue #300 / evidence PR #303, original Wilson–Majorana only. Human
operator Renko6626. Independent native Dot Astra AI reviewer (different
agent from the derivation, not a human referee or another model family);
audit of `soft_fisher132.md` at R131 PR base
`7fd7faa32a628a5b95cb378f9ede2b83860b1867`, frozen acceptance
`496b64b7c802cf87e13431a8b22630ea45a352a2`. No Codex; no G/score/route change.

**Verdict:** accept the stated actual, conditional response criterion and
full-vector quotient stability, within precisely its stated strict
subpole, ungated compact law and physical survival hypotheses. The
missing positive *connected* tangent response is not supplied.

## 1. Original-source geometry, uniform all-field Hessian

Read and verify the immutable inputs named by the author:
- R78 compressed_gibbs_heatbath.md `69cec95f49d52927e6a12e564e7cd27e2de68d43`
  §§1–2 (entire polynomial trace, R78 uniform sup error and finite read);
- R87 actual_scalar_source_entropy.md `ef917c7b875f30f4472b435d31505faea48424c1`
  §4 Eq.(5),(6) (actual D†D divided difference with repeated/zero eigenvalues);
- R127 soft127.md `8befc7180a636b7208879086355386cc75bf18de`,
  R130 soft_response130.md `166c4df2f8e82e7e1467b40d68e73bdcf364ef2f`
  §§1,3 (literal unheld four-run marks and disjoint B/C thin rosters);
- R131 soft_strip_quotient131.md `ee6192af574ff36153a6149be9fdf55751875626`
  §§2–3 and soft_stratified131.md `8bc1b281ea2124c2008916a222205a0f822f16e2`
  (same-law projection, actual adjacent loss, not a reduced Markov chain).

For the quaternion unit radius metric, geodesics exp(tA)U produce
Ad(exp(tA))=exp(2t[A]_cross). The complex spin projector has HS-norm
squared and trace norm both 2. Thus for one edge each directed hopping
block has first-derivative squared HS bound 16|A|² and second-derivative
nuclear bound 16|A|² (opposite direction transpose, AP seam sign unit
modulus). With no coincident ordered site pairs for N>2, sum the HS
squares at distinct directed blocks; for the nuclear norm use triangle,
which does not require orthogonal singular vectors. There is no sum of
absolute tangent norms squared producing a volume factor. Plaquette
product differentiation bounds the gauge part by a fixed incidence
constant times beta Σ|A|².

At arbitrary real fields let Q=D†D; polar extension D=U sqrt(Q) is unitary
even at zero singular values (square D). For nonlinear geodesic D'' the
trace terms are
  Tr[g(Q)(2D'†D'+D''†D+D†D'')].
The latter pair costs at most 2||g(Q)D†|| ||D''||_1; singular values of
g(Q)D† are sqrt(x)g(x) ≤ sqrt(d)/B_D from g≤min(d/B_D²,1/x), including
x=0. The quadratic first derivative terms and actual spectral trace
Hessian in Q have absolute bound Cd||D'||_HS² by R87 Eq.(5): each
|Q'ij|² ≤ (x_i+x_j)(|M_ij|²+|M_ji|²), where M=U†D'. Hence both same-sign
and opposite-sign contributions, including the nonlinear D'' terms, are
controlled with O(d) coefficient, not positive convexity.

For F_r−F_d the R78 polynomial is of degree ≤d in Q and every entry of
Q is quadratic in hopping entries. For rational tangent speeds, a common
rescaled time interval gives frequencies |frequency|≤4d max_e|A_e| in
the original time; the dimensionless degree multiplier and the period
cancel when differentiating the rescaled trigonometric polynomial twice.
The real uniform R78 sup error holds along this entire path. Passing
rational lengths to the finite real list at each N is legitimate by the
continuous two-jet. This bounds the second derivative by
C d² (max_e|A_e|)² eps_N, which is superpolynomial times Σ|A_e|².
This argument needs no analytic extension of a singular determinant or
imaginary-field law, and remains uniform when fixing an arbitrary set of
link coordinates (totally geodesic free-factor product). The author
correctly uses the *absolute* Hessian bound, not a lower Hessian.

## 2. Uncolored conditional Gram bound

On a product of unit S³, Ric=2 times the metric, independent of the
number of free factors. For the fixed local adjoint plaquette potential
P=4(1-c²)/3, c=fundamental half-trace, its partial gradient acts only
in the tested output link. It is gauge covariant, including the
orientation of an inverse link derivative, and locally center even.
The score div V+V L is gauge scalar; no color basis averaging replaces
the derivative. Each output component has O(1) smooth coefficients and
a bounded number of inputs. Hence the pointwise norm square of V_a and
Hilbert–Schmidt norm square of ∇V_a cost CΣ|a_e|². Input overlap does
not create another factor because the latter sum is over both derivative
inputs and *separate* output components; the fixed finite list-per-edge
version costs at most its fixed cardinality constant.

Check the integrated weighted divergence identity directly. For a
smooth vector field V on the fixed product conditional manifold and
density exp(L), s=div V+VL, integration by parts gives
  E s² = -E[V div V] - E[V(VL)].
On commuting covariant derivatives,
  ∇_i∇_j V^j = ∇_j∇_i V^j - Ric_ik V^k.
Integration by parts of the first piece gives the trace
(∇_j V^i)(∇_i V^j), plus Ric(V,V) and
V^i(∇_jL)∇_iV^j. The derivative of V in the second piece cancels the
last term and leaves -Hess L(V,V). Correct sign; trace of the square
need not be positive (not its HS norm); it is bounded above by HS-square.
No boundary term on compact free group factors; all chosen coefficients
may be fixed depending on the *frozen* observation. Smooth strictly
positive conditional density is literal exp(L) with a finite positive
conditional normalizer, so this identity is valid for *every* frozen
exterior, not merely typical fields.

E[s_e|O]=0 and conditional s-vector Gram G_O≤Cd I follow. This Gram is
not shown diagonal. For a coarser function of observation O, tower
preserves the Gram bound and centering; it would not justify directly
differentiating a discontinuous observation of the free link.

## 3. Normalized source response and true cumulative price

R130 whole read geometry makes F a finite smooth bounded cylinder
independent of all differentiated B links; after normalizing the positive
inner numerator the score is smooth in B alone. All complete plaquette
gradients used for V_e depend only on B, so differentiating its ratio
under the finite integral gives the *connected* identity (6). Any
pure-held determinant or Wilson factor cancels in this normalization.
This verifies the intended full actual log (not the bare gauge force),
and it also shows why the inactive collar cannot automatically supply a
nonzero derivative.

For O containing C and disjoint from the free test links,
  ||f-P_C f||² ≥ E Var(f|O) ≥ (Cd)^(-1)E||E[f s|O]||².
Here the first inequality is Hilbert-space conditional projection; the
second follows from the conditional adjoint test operator norm squared
≤Cd and conditional centering. Via IBP its vector entry is
−E[V_e f|O]. This also holds complex linearly by splitting quadratures.
Partition-refined observations are separately evaluated on the same law,
and averaging over K costs K; it is not a claim of independent classes
or of an arbitrary refined filtration whose innovation telescope.
Only the exact raw B→C→next-B sequence telescopes. On e_last≥cW²,
Σ_j (e_j−e_{j+1})/e_j≤log(e_0/e_last); when d,K,H polylog and
W~a with log(1/W)>>log beta, a fixed positive fraction of
~1/(WH) layers with J_j/e_j≥W^(1−η) contradicts survival for fixed η>0.
The lower tangent response is not proved: connected cancellations or
actual modes insensitive to all chosen tests remain possible.

## 4. Same-law quotient and normalization

R131 supplies ||f−fhat||²≤E_j≤poly(beta)D N^−3.8653125 with
fhat=P_(X_B,w_B,m)f. Do not differentiate this Borel projection or
condition IBP on the winding of a free edge. The bounded conditional
response operator on L² gives
  E||E[(f−fhat)s|O]||²≤Cd E_j
for the *whole* vector with no edge-count factor. Taking only the
coarser C labels O=Z_C is a separate conditional tower/Jensen step:
G_O≤Cd I still, and the original C response upper continues to hold.
Projection shat=E[s|Z_B,Z_C] has the same bound by conditional Jensen,
zero mean given Z_C, and E[fhat shat|Z_C]=E[fhat s|Z_C] exactly.
No reduced Markov assertion or identity P_ZC fhat=gtilde is required.

For relative response norm use scale (Cd e_j)^(-1/2). Orthogonal
projection also gives
  ||f/||f||−fhat/||fhat||||² =
      2(1−sqrt(1−E_j/e_j)) ≤ 2 E_j/e_j
(with actual projection error ≤ E_j if the bound is non-sharp).
All normalized scores legitimate under survival. Summing
actual errors over O(1/(WH)) layers, D≤H, gives
poly(beta)W^(-3)N^(-3.8653125) ≤ poly(beta)N^(-0.8653125).
The raw total squared response norm is O(log(1/W)); its product with
the vanishing total square-root error still gives o(1) at W≥c/N.
For partitioned observations combine the direct-sum responses with
1/sqrt(K) scaling; same error bound follows by averaging. When using
the coarser C label the comparison is with its own raw-coarse response,
not an equality to the full raw-C response. The coarse response can be
smaller, and no quantitative lower bound has been inferred.

## Exact independent diagnostics (finite only)

Companion `verify_soft_fisher_review132.py` independently implements
Hamilton quaternion polynomials, all right-invariant tangent signs and
SU(2) Haar moments on S³, including two free edges sharing true
plaquette potentials and single-free-edge frozen conditional histories.
A strictly positive polynomial density H² (not claimed to be the native
Wilson law) gives the exact Haar-polynomial identity:
weighted s²=(H div V+2VH)²; the Hessian log density term reduces to
2H HessH−2(VH)², making the nontrivial Ricci sign, cross-link covariant
derivatives, mean-zero score and source IBP all exact rational
integrals. Independent finite nonuniform coarse observation fixtures
check the full-vector response, tower and projected-test identities.
These diagnostics do not verify the analytic cofinal source response or
the uniform Wilson continuum proof. The author's strict Lean
`SoftFisher132.lean` checks finite weighted Gram dual, centering and
difference response; no end-to-end formalization asserted.

Actual replay: `python3 -I -B verify_soft_fisher_review132.py` returned
0; 6 verified source pins, 288 right-invariant bracket coordinate
identities, 36 exact weighted SU(2) Bochner/centering/IBP fixtures
(including frozen-link histories), and 80 coarse conditional-score/Jensen
mixed-history fixtures passed.
