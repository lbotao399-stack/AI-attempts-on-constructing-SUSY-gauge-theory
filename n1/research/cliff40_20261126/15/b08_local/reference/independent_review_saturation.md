# Distinct review of the complete compact-reference Gram estimate

27 November 2026, UTC. Human operator: Li Botao.
Reviewer: ChatGPT, GPT-6 Astra Pro, `/root/b08_connected_saturation`.
Author reviewed: ChatGPT, GPT-6 Astra Pro, `/root/b08_reference_response`.
Original Wilson–Majorana B08, Issue149 / PR166.

**Decision: accepted within the stated complete compact-reference scope.**
This is a separately attributed internal AI review, not external human
refereeing or formal proof-assistant certification. I independently
checked the analytic argument described below and replayed the author's
frozen verifier read-only. I requested one typesetting correction in
equation (3); it was fixed before the reviewed freeze. No analytic
correction was required.

## Frozen files and exact replay

| File | SHA256 |
|---|---|
| `complete_reference_gram.md` | `4ce4082e0809af70e843f8b74074bef4ec9259fda1b3a55d075ec85173fc3d3d` |
| `verify_complete_reference_gram.py` | `058e40c61a3705b8bcb5a8eb20641be91d93c5f35b5bdc479c471f2941f545d7` |
| `complete_reference_gram_certificate.json` | `151c95e9a0444cf5d8a6c3002fa6500eb7ca576fd67bc7de9526957728817ebc` |
| `source_registry.json` | `51988e7f47f19bb7a4567736dde1a4c8b7b8bdbd83491221b3354418b0bcb525` |

The scientific parent is
`e73b5f462ca661f3fee0d7b365915e79d7c921d9`; inspected main is
`d752d60d42443378ada25f04e6d5d80e5b13b9bc`. I read the imported
complete compact identification, physical Gram theorem, determinant,
mass-series, signal-window and transverse-defect statements where
used. Their six byte, SHA256 and Git blob records are checked by the
verifier.

Executed from this directory:

```text
python3 -I -B verify_complete_reference_gram.py --check
```

Result: **PASS, 50,547 exact checks**, with exact frozen-certificate
agreement. The additional full-grid fixture uses \(N=12,t=5\), all
\(12^3=1728\) original spatial momenta, all twelve thermal positions,
and mass coefficients through order two at \(-1/2592,0,1/2592\).
Its 84 symmetry classes retain their exact original multiplicities.
The ambient fine theory in this fixture has 248,832 Majorana
coordinates. The fixture is a separated finite algebra check; it is
not the \(t=N/3,N\ge15\) theorem or the large-period threshold proof.

## Complete source and sign audit

The fixed-period compact reference is taken before the large-period
limit. The imported compact proof integrates the flat-holonomy space
and evaluates the open-index two-gluino minor with the two complete
clover rows before contraction by the gamma matrices. Changing the
probe from \(\chi\) to \(S_0\) uses that same open-index statement;
it does not fix a holonomy to the identity.

I checked the charge-transpose change:

\[
C^{-1}(\gamma_r\gamma_s)^TC=-\gamma_r\gamma_s,
\qquad
C^{-1}(\gamma_r\gamma_s\gamma_0)^TC
=\gamma_0\gamma_r\gamma_s.
\]

It gives the four source-pair rows in equation (12), with the
opposite electric–magnetic sign in the \(S_0,S_0\) second trace.
This sign is consistent with the imported physical statement that
the original \(S_0\) selfcorrelator is nonpositive, while its
divergence norm is positive. All six clover planes, all 36 plane
pairs, four spinors and three colors remain in the exact trace check.

Translation of the two actual centered source differences gives

\[
\mathcal G_0^{\partial_0^cS_0,\partial_0^cS_0}(t)
=-\frac14\left[
\mathcal G_0^{S_0,S_0}(t+2)-2\mathcal G_0^{S_0,S_0}(t)
+\mathcal G_0^{S_0,S_0}(t-2)\right].
\]

The sign is negative, and the source order is unchanged. At the
stated \(N\ge15,t=N/3\), the least separation is at least three,
outside the clover contact. The antiperiodic continuation at the
negative probe slice is retained.

The two mixed shifted-source terms both equal \(\mu^0s_{2,0}\).
I independently expanded the two image shifts and obtained the two
complete brackets in equation (17). In particular, their first
bracket contains the term
\(-4B\sinh^2\omega_b\cosh\omega_b\cosh\omega_f\); the
second contains the full difference

\[
(E+B)\cosh\omega_f
 [\cosh\omega_b\sinh^2\omega_f-\mu^0(b-\cosh\omega_f)]
-B[\sinh^2\omega_b\cosh^2\omega_f
 +\cosh^2\omega_b\sinh^2\omega_f-(\mu^0)^2].
\]

Neither is replaced by a small signed mixed-current estimate.

At spatial zero, the electric and magnetic curvature entries are
\(-2/N\) and \(1/N\). Their complete contribution is
\(\ell_2(\mathcal G_0^{S_0,S_0})=-36U/N^4=-c_{2,0}\).
The exact factor \(\mu^0=[(1+m)-(1+m)^{-1}]/2\) and both
finite-power images give \((\partial_0^c)^2U=(\mu^0)^2U\)
and \(s_{2,0}=-\mu^0c_{2,0}\) there. Thus the shifted norm's
entire zero-spatial contribution, including harmonic curvature,
cancels exactly. Every mass derivative of that rational identity
also vanishes.

## Polynomial cancellation and full coefficient budgets

I checked the symmetric full clover strengths (18) and the exact
substitution (19). The two resulting denominators are
\(8(1+m)^2b^2\) and \(16(1+m)^2b^3\). The verifier inventories
all 161 and 259 numerator monomials, respectively. Each has weighted
degree at least eight. The additional full-cube bounds on the sums
of squares and cubes give the spatial powers stated for every mass
row; this is a global lattice estimate, not a truncation at small
momentum.

At radius \(1/(4N)\), the reciprocal denominators have complete
absolute coefficient norms below two, since both shifted real
denominators exceed \(1/2\). Grouping mass powers \(0,1\), then
\(2,3\), then all powers at least four gives exactly

\[
(2404352,8445696,1374784),
\qquad
(16337024,73146432,22533664).
\]

These are bounded by \(10^7\) and \(10^8\), respectively, in
each of their three positions. Positive-order mass coefficients
of the reciprocal denominators and of \(\mu^0\) are included.

I rederived the six prices in (26) by multiplying these full
coefficient bounds by \(U\), \(H\), and both bosonic image
combinations. The \(H\) estimate is the full two-inverse convolution
with its coincident contact; no scalar inverse coefficient is
divided out. The bounds on \(G_+\) and \(G_-\) retain the
periodic denominator. The six prices are

\[
240000000,quad120000000,quad60000000,quad
9600000000N,quad4800000000N,quad2400000000N.
\]

Every spatial momentum is present before the positive shell
majorant. The exact shell moments through degree ten give

\[
4720395566034104947782451200000000<10^{34}
\]

for the full coefficient of
\(N^{-10}(1+N|m|)^4e^{-N|\log(1+m)|/6}\).
This proves the complete shifted selfnorm estimate, including its
mass series, with the claimed power.

## Positive Gram bound and first two responses

The physical positive form passes to the fixed-period compact limit.
Its scalar-shift identity is exact, including mass-dependent shifts:

\[
\begin{aligned}
c_{2,0}\ell_2(\mathcal G_0^{\partial_0^cS_0,\partial_0^cS_0})-s_{2,0}^2
={}&c_{2,0}\ell_2(\mathcal G_0^{\partial_0^cS_0+\mu^0\chi,
                                      \partial_0^cS_0+\mu^0\chi})\\
&-(s_{2,0}+\mu^0c_{2,0})^2.
\end{aligned}
\]

Consequently the positive numerator is bounded by the complete
shifted selfnorm times \(c_{2,0}^3\). This is a genuine upper
bound on a positive Gram expression. Smallness of the signed
defect alone is not used as an upper bound.

The published current coefficient price and the actual Wronskian
floor give the unrounded constant

\[
\frac{(4\cdot10^9)^3\,10^{34}(1250000)^2}{99^2}
=\frac{10^{75}}{9801}<2\cdot10^{71}.
\]

The residual exponential is
\(e^{(4/3)N|\log(1+m)|}\le e^{2M}\). This verifies (5).
The period threshold \(10^{18}(1+M)^2e^{M/2}\) contains the
previous Wronskian domain and gives the exact upper value
\(1/[5(1+M)^4]\), hence a number below \(1/4\).

For derivatives I checked the complete numerator coefficient bound
\(2\cdot10^{63}(1+N|m|)^6N^{-22}e^{-2N|\log(1+m)|/3}\).
It retains the subtracted mixed square. I also checked the
Wronskian coefficient price \(10^{25}(1+N|\log(1+m)|)N^{-9}
e^{-N|\log(1+m)|/3}\), from both differentiated-current identities.
Its ratio to the real floor is bounded by
\(2\cdot10^{29}(1+M)e^M\).

The quotient by the square of the Wronskian has the exact second
derivative multiplicities \(1,-4,-2,6\). The scaled coefficient
prices 4 and 32 give the stated first and second bounds (7) and
(8). Positivity is not differentiated, and no zero-free complex
Wronskian disk is assumed: the full quotient rules are applied
at the real nonzero denominator with separately controlled jets.

## Zero-mass sharpness

I independently rescaled the complete weight-eight terms. With
the existing continuum variables, their contributions to the
limiting shifted norm are

\[
\frac32\sum_{\boldsymbol x\ne0}
\left[
\left(q^8+2q^4\sum_jx_j^4+q^2\sum_jx_j^6\right)GU
-\left(q^2\sum_jx_j^6-\left(\sum_jx_j^4\right)^2\right)G'H
\right].
\]

The factor \(3/2\), the negative sign of the second term, and
both thermal denominators agree with the full finite expressions.
The second polynomial is nonnegative because it equals

\[
\sum_{i<j}x_i^2x_j^2(x_i^2-x_j^2)^2.
\]

The first polynomial is strictly positive at every nonzero axial
momentum. At \(u=1/3\), \(G,U,H>0\) and \(G'<0\), so the
complete limiting sum is strictly positive. The same global
shell estimates dominate the higher-weight terms and justify
dominated convergence of all spatial modes. The harmonic norm
contribution is identically zero before this limit.

At zero mass, the exact mixed trace has an \(N^{-8}\) bound, as
in (38), so its square vanishes after multiplication by \(N^{14}\).
I checked this directly from the exact scalar factor
\((w^2+\sum_j(1-\cos k_j)^2)/(2b)\), the complete image bounds,
and the degree-five and degree-six shell moments. Thus it cannot
cancel the positive leading norm contribution.

The imported current limit retains its harmonic constant 18, and
its full time derivative is strictly negative. The term containing
the first current trace vanishes by its stated limit and the
uniform differentiated-current bound. Therefore \(N^4\) times
the full ratio converges to the strictly positive value (37)
multiplied by (40). The four-power gain is sharp for this ordered
compact-reference limit; it is not a conclusion from a numerical fit.

## Scope decision

The accepted theorem is a complete fixed-period compact-reference
positive Gram estimate, its first two real mass responses, and
the stated zero-mass sharpness result. It retains every spatial
mode, both images, harmonic curvature, both centered source
differences, and all propagator contacts needed by the mass
coefficients.

No Yang–Mills mass gap or interacting physical exponential
clustering hypothesis enters. The finite reference image bounds
are not asserted to be interacting correlation estimates. The
result does not control the interacting source error, either
independent coarse integration, the shifted critical center,
endpoint signs, or the physical trajectory derivative. The
common physical partition cancels from the ratio, and no new
partition floor or full C15 prerequisite is introduced.

**Original B08 remains open. Accepted Wilson score: 40.**
