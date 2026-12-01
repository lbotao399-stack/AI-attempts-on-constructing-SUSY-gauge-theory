# Independent AI review: terminal curvature energy and complete currents

24 November 2026, Pacific date. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, source agent.
Author of the reviewed proof: coordinating agent, the same AI system.
This is an independently worked AI mathematical scope review, not
external human refereeing or formal verification.

Reviewed: [terminal_curvature_energy.md](../terminal_curvature_energy.md),
against the canonical input
8316bf4e302d1e3c734f433907e174c983628666 and its terminal reference,
local-upper extension, complete terminal source interface, and original
Wilson current normalization.

**Decision:** accept the stated fixed-terminal reference theorem and
its sufficient interacting tests. Do not promote them to original
fine-current transport, an actual interacting trajectory, C14, or C15.

## 1. Same-action scalar exponential moment

The cited local-upper proof supplies the actual global contraction
\(S_j(F_sU)\le S_j(U)/2\), because its image lies in the specified
near-flat set. Its injective Haar Jacobian lower bound is \(s^d\).
The change of variables therefore gives
\[
 Z_{\rm gauge}(g)\ge s^d
       \int e^{-S_j(U)/(2g^2)}\,dU,
 \qquad
 \frac{\int e^{-S_j/(2g^2)}\,dU}{Z_{\rm gauge}(g)}
       \le s^{-d}.
\]
Every parameter of the same scalar function \(S_j\) is fixed in this
comparison. A physical running function is not evaluated at a new
coupling. The inferred moment of order \(k/2\) uses the exact maximum
\[
 \sup_{x\ge0}x^{k/2}e^{-x/2}=(k/e)^{k/2}
\]
and the actual global lower comparison \(S_j\ge c_{\rm gauge}S_W\).
The moment and normalizer statements have different coupling scopes:
the scalar moment holds for \(g>0\), while the signed Majorana lower
bound retains its stated \(g_*\) and mass interval.

## 2. Current coefficient and original color normalization

Write the original color coefficient vector of \(F\) in the prescribed
basis \(T_b=-i\sigma_b/2\). With
\(\operatorname{tr}(T_bT_c)=-\delta_{bc}/2\),
the trace functional on a complete spinor-color row has norm
\[
 \frac12\biggl(\sum_b|F^b|^2\biggr)^{1/2}
 =\sqrt{-\operatorname{tr}(F^2)/2}=\|F\|_{\rm op}.
\]
This checks the factor in equation (10) of the proof without altering
the physical color or spinor space.

The original current sums ordered distinct plane indices.
Pairing the two orientations gives exactly the factor two in its
complete row bound. The four clover leaves satisfy
\[
 \|F_{\mu\nu}\|_{\rm op}^2
 \le\frac14\sum_{\text{four leaves}}\|I-U_p\|_{\rm op}^2 .
\]
Counting all four occurrences of each elementary plaquette proves
\[
 \sum_{x,\mu<\nu}\|F_{\mu\nu}(x)\|_{\rm op}^2
          \le S_W/2.
\]
All multiplicities are retained on periodic quotients.

For the sum of source radii at a site, Cauchy--Schwarz over the six
planes and all sites consequently gives the current source exponent
bound
\[
 \frac{2\sqrt3\,h}{\sqrt{c_{\rm gauge}}}
 \left[\sum_x\left(\sum_{\mu,a}\rho_{x,\mu,a}\right)^2\right]^{1/2}
 \sqrt{S_j/g^2}.
\]
The inequality \(uv\le u^2/4+v^2\) gives exactly the constant
\(12h^2/c_{\rm gauge}\) in the complete exponential estimate.
No component of the output spinor or full source polynomial is
removed in this calculation.

## 3. All degrees and signed normalization

The terminal Berezin functional is bounded by every complementary
Pfaffian at radius \(h=M^{-1/2}\), with constant \(M^n\).
This is a polynomial bound at singular fibers, not an inverse of the
physical Dirac matrix. It includes the empty coefficient, all contacts,
and complete saturation.

Combining this bound with the actual signed reference lower bound
\(Z_{\rm ref}\ge zZ_{\rm gauge}\) gives the displayed
\(A_{\rm terminal}s^{-d}\) source constant. The scalar positive measure
is used only after the full unnormalized Majorana polynomial has been
bounded. The signed numerator and denominator are not replaced by a
positive fermion ensemble.

## 4. Every curvature-pair channel

For the six original planes, the identity
\[
 |\operatorname{tr}(F_\alpha F_\beta)|
 \le\|F_\alpha\|_{\rm op}^2+\|F_\beta\|_{\rm op}^2
\]
assigns coefficient \(2\rho_{\alpha\alpha}\) to a diagonal pair and
one coefficient to each off-diagonal incidence. The condition
\[
 2\rho_{\alpha\alpha}+\sum_{\beta\ne\alpha}
                   \rho_{\min(\alpha,\beta),\max(\alpha,\beta)}
       \le c_{\rm gauge}/4
\]
therefore pays at most \(S_j/(8g^2)\).
For the current use \(uv\le u^2/8+2v^2\), paying another
\(S_j/(8g^2)\) and exactly \(24h^2/c_{\rm gauge}\).
Their joint source exponential uses at most \(S_j/(4g^2)\).
All six diagonal and fifteen off-diagonal coefficients remain;
the full commuting Taylor series is controlled.

## 5. Interacting relative-energy test and C10

If \(e^{-S_j/(4g^2)}\|R_j-1\|\le\delta\), the complete minor bound
gives
\[
 |Z_{\rm phys}/Z_{\rm ref}-1|
       \le A_{\rm terminal}s^{-d}\delta .
\]
The stated test \(\delta\le s^d/(2A_{\rm terminal})\) is sufficient.
For a source polynomial with the same energy allowance,
\[
 \|R_jP_j\|
 \le(1+\delta)B_{\rm source}e^{S_j/(2g^2)},
\]
so the second use of the same scalar exponential moment is valid.
No field-dependent scalar compensation is discarded.

For the direct logarithmic input test, the exact remainder estimate is
\[
 e^{-x/4}(e^{v+\epsilon x}-1)
 \le(e^v-1)
       +\frac{e^v\epsilon}{e(1/4-\epsilon)},\qquad
       0\le\epsilon<1/4.
\]
It retains the whole interaction. Its smallness remains a substantive
test of the generated density.

For the final C10 conversion I checked the unchanged Gaussian
reference factor \(2^n\), complete quadratic norm
\(e^{nH^2(M+2)}\), actual terminal kernel factor
\(e^{32V/g_{\rm last}^2}\), and the factor two from
\(Z_{\rm phys}\ge Z_{\rm ref}/2\).
The tests at exterior radius \(H\) are additional actual tests;
bounds at \(h=M^{-1/2}\) do not imply them. The proof says so.

## 6. Accepted scope and remaining requirement

The current in the proved bound is the actual current built from
the retained terminal links and terminal Majorana field.
The calculation does not identify it with the ultraviolet transport
of the original fine current. That transport contains its original
source translations, contacts, composite coefficients, and nonlinear
interactions, all of which must satisfy the separate source test.

Constants depend on the fixed terminal geometry and terminal widths.
The result supplies a proved reference bound and usable sufficient
tests. It supplies no thermodynamic source bound, no critical bare-mass
trajectory, and no complete C14 or C15 acceptance.

Validation performed: independently recalculated all displayed
color, clover, source-radius, moment, normalization, and C10 constants.
No numerical experiment was substituted for these inequalities.
