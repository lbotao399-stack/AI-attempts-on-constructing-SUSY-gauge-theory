# Independent R132 review — coherent active-strip displacement

D06 Issue #300 / evidence PR #303; original Wilson–Majorana only. Human
operator Renko6626. Independent native Dot Astra AI reviewer (not human
refereeing or model-family-distinct signoff). Audit of
`soft_coherent_shift132.md` (derivation before the execution receipt
07058dc632abc0f8cfcbbf72a1228bbf069c3db2), R131 input
7fd7faa32a628a5b95cb378f9ede2b83860b1867, frozen criterion
496b64b7c802cf87e13431a8b22630ea45a352a2. No Codex or score/G change.

**Verdict: accept the conditional displacement criterion.** The proof
applies to the ungated compact law and original four-run source, not to
the hard-gated conditional density and not to arbitrary observation
dependent shifts of the free coordinates. It establishes a bound on
normalized shift-response given the *actual* adjacent loss and a
sufficient test for that loss; a positive response lower is unpaid.

## 1. Absolute Hessian to conditional Rényi bound, with the correct sign

Inputs checked: soft_fisher132.md
ef585ed6870a3008441a9dbddedc8f13250d67b9 §2 (audited separately this
round); R78 compressed_gibbs_heatbath.md
69cec95f49d52927e6a12e564e7cd27e2de68d43 §§1–2; R87
actual_scalar_source_entropy.md ef917c7b875f30f4472b435d31505faea48424c1
§4 Eq.(5),(6); R127 soft127.md 8befc7180a636b7208879086355386cc75bf18de;
R130 soft_response130.md 166c4df2f8e82e7e1467b40d68e73bdcf364ef2f;
R131 soft_strip_quotient131.md ee6192af574ff36153a6149be9fdf55751875626.
The all-field, all-tangent absolute Hessian bound of the full positive
log density L gives h''(s)≥−K_d S on the true product geodesic with
fixed array A and S a deterministic squared-norm bound.

For `q≥1`, 0 and qt convexly interpolate t, with coefficients
1−1/q and 1/q. Convexity of h(s)+(K_d S/2)s² yields
  q(h(t)−h(0)) ≤ h(qt)−h(0)+(K_d S/2)q(q−1)t².
This holds for either sign of t, including q=1. Exponentiate;
conditional density at the fixed O is e^L relative to free product
Haar normalized by its actual positive conditional partition.
T_t fixes O, and the array is fixed when O is held. Thus the change
of variables T_qt preserves free Haar and integrates the remaining
e^{h(qt)−h(0)} exactly to one. No additional measure comparison,
rank term, force variance or number of active edges enters.

For the likelihood definition Λ_t(U)=exp(L(T_t U)−L(U)), the
pushforward of μ by T_t (conditioned on O or integrated over O)
has density Λ_−t; the minus sign follows by changing U to T_t U.
Both signs satisfy the same moment bound. This logic allows O-adapted
arrays, but not a generator depending on a shifted free edge or a
free-edge-dependent freeze rule. The note explicitly uses the former.
If a hard-gated density were substituted, translation could leave its
support and the crucial normalizer and log convexity proof would fail.
No such substitution is made.

## 2. Genuine raw-link displacement, gauge equivariance

Select one forward direction μ and a different spatial coordinate ν
using even ν base-coordinate parity. On the even torus, opposite
parallel μ edges of a μν elementary face have opposite parity,
including wraps, so each designated complete face reads one shifted
μ edge (or, after omitting boundary/dangling links, at most one; a
designated face incident to a selected edge reads exactly one).
If μ is one of the spatial axes, the remaining two spatial axes
give a perpendicular reference loop; if μ is temporal there are
three choices. Restrict to complete faces and vertices admitting the
required reference full-slice loop, as in author's prescription.
All edges of a reference loop are frozen because they are non-μ.
Its holonomy conjugates at base x; the real adjoint skew map to an
imaginary quaternion is equivariant and center blind. The global
sum of squared weighted norms is invariant, so the normalized array
transforms with the same site-gauge law, including the zero-array
fallback. Hence T_t commutes with local site gauge. It is not
necessary to invoke any additional center lift or winding selection.

The positive density is Haar-equivalent on each finite field space.
Each reference loop has a fresh distinct Haar edge under product
Haar and so its holonomy's adjoint is angle-zero or angle-π only
on a null set. Nonzero deterministic weights then give nonzero A_e
almost surely (as long as the family is nonempty and at least one
weight is nonzero). With |t|<1 and |A_e|≤1, exp(tA_e) is noncentral
when t A_e≠0. On the selected stored quaternion coordinate,
designated face half-trace c and displaced half-trace c' are real
unit-coefficient linear forms. For an inverted occurrence take
quaternion inversion into the linear form. Left multiplication by
q0=exp(tA_e) or the corresponding right multiplication conjugation
cannot send a nonzero coefficient vector to itself or its negative
unless q0=±1 (nonzero quaternion is invertible). Thus c'−c and c'+c
are both nonzero linear forms, and equality c'^2=c² is confined to
the union of two proper hyperplane sections of S³. These are Haar-null
also conditional on the other coordinates by strict positivity.
The genuine adjoint trace changes, not merely a raw redundant gauge
phase. This is a qualitative statement at finite cutoff; it gives no
uniform size of adjoint change or connected source response.

## 3. Normalized displacement bound (no fitted covariance)

R130 actual raw geometry supplies C measurable g=E[f|C,m] and literal
ell=||f−g||²=e−e_next. For any fixed-O T_t, g(T_t U)=g(U);
triangle inequality squared gives
  D_t=E|f∘T_t−f|²≤2ell+2E|(f−g)∘T_t|²
      =2ell+2E Λ_−t |f−g|².
This exact sign and equality hold for the pooled experiment because
O includes the observed mass and T does not change its prior.
The source-square law |f|² μ/e ignores any f=0 set; on its complement
the squared relative response cancels |f|², so risk ≤D_t/e rather
than necessarily equality. No independent conditional redraw is
asserted, and f can be complex.

For p>2q/(q−1) and q>1, write
  1/(2q/(q−1))=(1−θ)/2+θ/p
with θ=1/[q(1−2/p)]. Conditional likelihood moment (uniform over O)
gives ||Λ_−t||_q≤exp[K_d S(q−1)t²/2] at each admitted mass. Hölder
and L²–L^p interpolation produce exactly formula (4). The R87
per-mass extensive scalar MGF input for the R127 bounded four-run
profile gives ||F||_p²≤C p B'_m at p=ceil(beta)+8, as used in the
pinned R130/131 source norms. Both f and g conditional projections
are contractions on L^p; Minkowski costs the factor 4. Averaging
over the observed-mass experiment does not require a mixture
MGF or higher moment of B'_m: with the same θ, use ordinary Hölder
directly on ell_m^{1−θ}(C p B'_m)^θ to bound by
ell^{1−θ}(C p E_m B'_m)^θ.

Set p=q=ceil(beta)+8, θ=1/(q−2), t²S≤c/(d q). Then the likelihood
L^q cost is O(1). Under e≥cW², M=C p B'≤poly(beta) and W≥c/N,
(M/e)^θ≤C by log N=beta/4. Since 0≤ell/e≤1, the first linear loss
is also bounded by (ell/e)^(1−θ). This proves (5) uniformly. At
ell=0, f−g vanishes a.s. and strict positivity/same-frozen Haar
pushforward preserve this null set, so D_t=0. The identity need not
hold uniformly at an arbitrary ratio e=0 (division only in survival).

Cumulative actual raw losses telescope logarithmically as in
R130/131; with L~1/(WH) layers and H poly(beta), Markov counting
implies on all but a fixed exceptional fraction
ell_j/e_j≤C WH log(1/W) in the physical W~a calendars. The exponent
correction on this small threshold remains bounded because
θ log(1/W)=O(1). Conversely on a fixed positive fraction, a genuine
D_t/e≥W^(1−η), 0<η<1, forces ell/e≥c W^(1−η) since the
1/(1−θ) exponent correction is O(1) on W≥c/N. For η≥1 the lower
criterion as stated is no weaker (if it can hold; the same argument
or a smaller fixed exponent applies). Summing these lower costs
would exceed the log budget on the physical calendars; the note
correctly leaves their actual proof open. The per-mass selection,
per-mass average and original common physical source criterion are
not changed. No reduced Markov/differentiability assertion.

## Independent exact checks

`verify_soft_coherent_shift_review132.py` pins the same original
inputs and the actual same-round Hessian proof. Exact rational
semiconvex polynomial secants include negative t and nonintegral q;
a nonuniform finite field with additional frozen labels checks actual
adaptive *inverse* likelihood and normalized response inequality
independently of the author. Interpolation is tested by clearing
rational exponents, with q=p=4,6,8. A separate masswise Hölder fixture
uses only linear mass averages, and the real even periodic spatial
graph checks the target/reference free-edge roster. These are finite
mechanical consistency checks, not a proof of the native field
Hessian, physical source response lower, or a continuum theorem.

Actual replay `python3 -I -B verify_soft_coherent_shift_review132.py`
exit 0: 6 source pins, 288 exact semiconvex secants, 600 frozen-adaptive
inverse-likelihood checks, 300 exact residual interpolation checks,
100 mass Hölder checks, 4,752 native even-torus target/reference
face counts.
