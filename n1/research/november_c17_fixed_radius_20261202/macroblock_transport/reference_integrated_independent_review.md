# Independent review of reference-integrated complete Majorana source transport

Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/acceptance_audit`. Human operator: Li Botao. This is a distinct internal AI mathematical and scope review, not external human refereeing or a Lean certification. The reviewer did not author the main derivation. It is separate from both frozen earlier source-transport reviews.

## Verdict and exact reviewed bytes

**Accept equations (11), (19), and (24), with their stated fixed negative mass gap, eventual pure-pressure threshold, actual kernel hypotheses, and regular-reference normalization.** The new result pays the required initial fine-curvature complement under the actual positive regular law and integrates the original fine Majorana Gaussian with every finite original row word. It retains all twelve terminal sources and every terminal contact. At fixed depth its displayed reference-normalized bound tends to zero in the stated minimum-stiffness regime.

Conversion to the original signed partition units still costs exactly `Z_*/|Z_N|`. No bound on this factor, common tuned trajectory, depth-uniform induction, specified-terminal posterior estimate, or scored milestone closure follows from this review.

Reviewed SHA-256 values:

| File | SHA-256 |
|---|---|
| `reference_integrated_source_transport.md` | `2bd404f29e9be6eca0b6e4a30c0950cc98ce3e4dd62bfc8d8a380a6f6a81b974` |
| `verify_reference_integrated_source_transport.py` | `020023face0fe1a7ead2507740cb0eaafd95b132f9ca257b0c3eb1c5b43dbd58` |
| `reference_integrated_sources.json` | `d45d051ecf352877ee0e2b19b09195ab5676997ca32cdb829bcb828cc031ed36` |
| `reference_integrated_verification.json` | `9e9ab5b4d43965b9c3a1c91ff8d9afbf7461567fefdfbb483e2fa2ec5453ae73` |

The frozen deterministic and forward packets are still pinned respectively at recipient commits `f58bb8492022d9c07403c394197209f084f2117a` and `c66d4af9e075bc516e8b88b4318e7d1a9bca5c34`. Their reviewed proof bytes remain unchanged.

## Independent mathematical checks

### 1. The same regular mask is used at both stiffnesses

The reference is the curvature-only, translation-covariant mask from the pinned `regular_reference_ward_moments.md`. Its threshold and the lower mass endpoint `d_0` are fixed. At fixed period and mass, its matrices and `p_*` are independent of the auxiliary gauge stiffness. Thus the partition at `beta/2` in equation (7) uses precisely the same `p_*` as the partition at `beta`.

This distinction matters: the separate anchored phase note also discusses stiffness-dependent box anchors and a moving lower mass bound. Those constructions are not imported here. Only its declared adjoint-curvature proxy supports the curvature-only reference definition. Differentiating a stiffness-dependent mask, or silently changing it between the two partitions, would invalidate the displayed argument; neither occurs in the frozen proof.

The original eight covariant Wilson hops each have operator norm at most one, including the original temporal seam. With diagonal `(4-d)I` and full onsite mask of norm at most one,

\[
\|D_m\|\le12-d,\qquad
\|A_*\|\le13-d<14.
\]

There are `12V` singular values, the original charge matrix is unitary, and the regular singular floor is `g`. The resulting Pfaffian bounds are exactly

\[
g^{6V}\le |p_*|\le14^{6V}.
\]

The exponent is `6V`, not `12V`. This estimate is all-field and does not require the physical Pfaffian to be nonzero.

### 2. The pressure input gives the claimed energy constant with its eventual quantifiers

I read the pinned pure-pressure theorem at `e06f7e5fc21501a25af30fe8ba3a90ac63f25271`. Its same-period ratio is uniform for fixed stiffness ratio in compact positive intervals and for periods satisfying `N >= 2 ceil((log beta)^2)`. Taking the ratio `1/2` and error budget one yields

\[
\frac1V\log\frac{Z_{\rm g}(\beta/2)}{Z_{\rm g}(\beta)}
\le\frac92\log2+1
\]

for an eventual threshold independent of the period and fermion mass in this application. The source supplies no numerical value for this threshold. The manuscript correctly retains it and does not assert the inequality at every `N >= 36`.

Jensen's inequality is applied to the actual positive probability `nu_*`, with the same regular weight on both sides:

\[
\frac\beta2\mathbb E_{\nu_*}E
\le\log\frac{Z_*(\beta/2)}{Z_*(\beta)}
\le6V\log(14/g)+
\log\frac{Z_{\rm g}(\beta/2)}{Z_{\rm g}(\beta)}.
\]

Therefore the numerator of equation (8) is exactly

\[
12\log(14/g)+9\log2+2.
\]

No differentiation of a field-dependent logarithm, local conditional-density comparison, or independence of plaquettes is needed.

### 3. Translation pays the complete initial fundamental-curvature footprint

Translation of the antiperiodic temporal seam is a unitary change of fine fermion variables. The modulus of the regular Pfaffian and its positive law are translation invariant. For one fixed plaquette orientation this gives its expected price bounded by `E_{nu_*}E/V`. There is no assumption of equality between different orientations, and division by six would not be justified.

The frozen forward theorem needs the cover box of radius `H_0+2`, including the frame dependence outside the original macrocell. Its plaquette count is bounded by `6(2H_0+5)^4`. Fundamental SU(2) chord squared equals twice the plaquette price. Markov's inequality followed by the union bound therefore gives the factor `12(2H_0+5)^4/(beta r^2)` in equation (11). Periodic repetitions do not enlarge the count. The bound pays fundamental center defects as well as adjoint curvature defects and uses no plaquette independence.

### 4. The all-row cofactor estimate preserves every original contact and physical zero mode

The cited outer-circle argument in `saturated_odd_source_locality.md` applies to arbitrary ordered rows before its later odd-region locality assumption is used. Its complete reduced source border contains the full regular contact block `R A_*^-1 R^T` and all active source columns. Orthonormalizing the complete row family restores `sqrt(det(RR^dagger))`; dependent rows give zero.

For `2k` original rows the outer-circle subset expansion has at most `4^k` terms. A term with `2h` active attachments costs `g^-h g^-(k-h)` and at most `exp(5h/4)`, while retaining the common nonnegative damping. Hence

\[
|p_R|\le |p_*|
e^{-7\operatorname{Tr}(D^\dagger D)/64}
\left(\frac{4e^{5/4}}g\right)^k
\sqrt{\det(RR^\dagger)}.
\]

Here `D` is the pinned source's reduced active contraction, as explicitly distinguished from `D_m` in the manuscript. Removing the damping only from this upper bound and applying the exterior-volume bound gives equation (14). No physical Wilson inverse or division by the physical Pfaffian is used. Empty active spaces and source saturation at a zero physical vacuum remain included.

### 5. The native Gaussian sign and terminal ordering are exact

I checked equation (15) against the pinned native saturation identity. Its Gaussian is the original negative exponent `exp(-lambda^T A lambda/2)`, and its normalization is `1/Pf(C)` in the original top-coefficient order. Since the fine dimension is `12V` and `6V` is even, the vacuum is exactly `Pf(A)/Pf(C)`.

For a terminal blade of degree `k` following `ell` original fine rows, moving its terminal generators to the left gives

\[
(-1)^{k\ell+k(k-1)/2}.
\]

This phase follows from the `k ell` crossings through the original row word and the `k(k-1)/2` crossings among source-row pairs. It is retained in the full polynomial and in the replay. A positive Gaussian exponent would alter relative source coefficients and could not be dismissed as a single convention-independent overall sign. The frozen proof contains the corrected native negative exponent.

Both compared polynomials retain the same fine Gaussian, original source rows, gauge coefficients, and actual gauge density. The direct comparator includes precisely the previously declared normalized added contact `(L-3)/(2L)`. No new direct-block normalization is substituted.

### 6. All twelve terminal degrees and the full contact norm are paid

Each terminal mean row has norm at most `L^-1/2`. The multilinear difference of a terminal blade of degree `k` contains exactly `k` single-row differences. Summing over all terminal blades uses the exact identity

\[
\sum_{k=1}^{12}\binom{12}{k}k x^{k-1}=12(1+x)^{11}.
\]

With the manuscript's row factor `gamma`, this gives the coefficient `12 gamma r_xi` and power eleven in equation (16). The undifferenced polynomial has power twelve. Odd total fine-row counts vanish; retaining their nonnegative upper bounds is harmless. No terminal degree is dropped.

The terminal norm is the declared exterior decomposition norm. A quadratic skew form has cost at most half its nuclear norm times `r_xi^2`. The original twelve-dimensional spin-color space contains six skew singular pairs, and the original spin charge matrix is unitary. This gives exactly

\[
\left\|-\frac12\xi^TcC^{-1}\xi\right\|_{r_\xi}
\le6r_\xi^2\|c\|.
\]

This reasoning does not identify the exterior norm with a coordinate coefficient norm. Along the contact segment, `0 <= c <= c_* I`; differentiating its even Grassmann exponential proves equation (18). Combining the mean telescope and the complete contact difference proves equation (19). The fine Gaussian has already been integrated through its undivided coefficients, so the extensive generic extraction factor `r_lambda^(-12V)` is absent for these finite original row words.

### 7. Equation (24) integrates the actual fine and forward laws

The displayed left side of equation (24) includes every initial gauge field, every intermediate gauge field and physical tag, the actual joint tag/noise density, and the complete Majorana-integrated source difference. The incoming factor is `exp(-beta E)/Z_*`; the physical signed or complex cofactor phase remains inside the integral. The positive reference is introduced only for an absolute upper bound.

Conditional forward-noise tails are uniform in the incoming field and current physical tag under the frozen theorem's supplied `Branches` hypotheses. Consequently their union bound can be integrated against `nu_*` without assuming independence from the initial cap. The last actual kernel has mass one. The triangle inequality therefore yields the stated norm integrated over terminal probability Haar. It does not yield a posterior estimate at a specified terminal field.

Substitution of the good-event bounds gives exactly `36 gamma r_xi epsilon/(5 sqrt(L))` and `3 r_xi^2 epsilon^2/128`. Substitution of the global bounds gives exactly `24 gamma r_xi/sqrt(L)` and `(L-3) r_xi^2/L`. The complete good and complementary contributions in equation (24) thus have their displayed constants.

Finite original gauge-marked polynomials are covered by summing over all their original words with the stated coefficient and row-norm costs. A source count or row norm growing with the cutoff must retain that dependence. Independent Ward histories still require separate original fine and forward integrations.

### 8. The convergent regime is fixed depth and fixed mass gap

With the manuscript's actual minimum stiffness `B`, the choice `epsilon=B^-1/3` makes the fine-cap price bounded by the explicit constant in equation (26) times `B^-1/3`. The logarithmic derivative of the noise tail is `3/[2(1+a)]-r^2/2`. Condition (27) is sufficient to make this nonpositive for every actual stiffness `a_j >= B`.

The tail in equation (28) then has the displayed exponential in `B^(1/3)`. Applying `exp(x) >= x^6/6!` gives exactly the stated algebraic `B^-1/2` upper bound. The two good-event terms carry `B^-1/3` and `B^-2/3`. All factors depending on depth, patch radius, the mass floor, terminal norm radius, and original source rows remain explicit. At depth one the means and contacts agree identically, as the manuscript states.

These calculations prove reference-normalized convergence at fixed dependencies. They do not prove uniformity as depth grows or `d_0` tends to zero. Equation (29) correctly leaves `Z_*/|Z_N|` unpaid when converting to physical signed units.

## Source integrity and replay actually checked

I independently fetched the eleven immutable sources recorded in `reference_integrated_sources.json`, read the cited definitions and supplier arguments, and recomputed both their Git blob SHA-1 and SHA-256 values from the cached bytes. All eleven pairs agree with the manifest. The source audit includes the original Wilson stencil and its explicit adjoint matching, the curvature-only regular reference, the native saturation orientation, the arbitrary-row outer-circle argument, the same-period pure pressure theorem, and both frozen transport packets.

The Wilson stencil comparison uses the matched local coefficients with the recipient's actual representation and temporal seam. It does not transfer the donor QCD gauge law, all-seam boundary conditions, or Dirac flavor normalization. Likewise, importing the displayed pinned PR #268 lemmas does not certify that whole unmerged pull request.

I independently ran:

```sh
python3 -I -B n1/research/november_c17_fixed_radius_20261202/macroblock_transport/verify_reference_integrated_source_transport.py --json
```

Result: exit `0`, **523 exact assertions**, **86,016 terminal coefficient comparisons**, and **32 native bordered Pfaffian checks**. The coefficient count is 21 complete comparisons of all 4,096 blades of the twelve-terminal-variable algebra. It is not a count of physical Haar samples. The replay includes original negative-Gaussian orientation, odd-row vanishing, singular physical vacuum saturation, negative vacuum sign, complete row telescopes, all contact degrees, noncommuting rational color fixtures, the finite Jensen and union-bound arithmetic, and an explicit control against unjustified division by six.

The replay uses integers and rational arithmetic for its finite fixtures. Its probability examples are algebraic controls, not a replacement for the analytic pressure or actual multi-link integration argument. No physical multi-link Haar integral, numerical pure-pressure threshold, or Lean build was executed. The general integration and convergence claims rest on the displayed proof and its pinned premises.

## Acceptance boundary

This is a substantive supplier improvement: the initial fine-cap complement is now paid under the actual regular law, and the original fine Majorana Gaussian is completely integrated without the former extensive generic coefficient-extraction loss. The full terminal source polynomial and original physical phase remain intact.

The current map `1.5.0` does not assign a separate scored atom to this bounded result. The open-draft reviewed assessment at `62730ff0206b84aa915a358827b7b88c0dc86755` remains `40.48 = 1012/25`; this is not a claim about a current-main score. The same assessment blob is `e253fdda1645619f74d8a6841bd0f99ff0d7bf1a`. No ledger or rubric change is supported.

In particular, B08.3.3 still requires the actual negative-side physical tuning signal on the common family, with the original complete signed observable and a usable margin. The new estimates are absolute bounds and do not provide that sign. The C14/C15/C17/C18 acceptance obligations also retain the physical signed-normalization comparison, actual critical-trajectory domain, or depth/current-volume controls specified in their existing criteria. Their requirements must not be weakened or divided to manufacture credit.

**Review disposition: accepted as the stated fixed-depth, fixed-gap, complete-source result in regular-reference units; score change supported: zero.**
