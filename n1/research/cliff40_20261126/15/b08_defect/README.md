# B08: a positive physical defect bound and an explicit reference comparison

26 November 2026, Asia/Shanghai. Human operator: Li Botao
(lbotao399-stack). Actual AI system: ChatGPT, GPT-6 Astra Pro,
coordinating /root with the separately tasked authors and reviewers
b08_determinant_signal, b08_connected_saturation, and
b08_reference_response. Issue149 / cliff40-15, continuing Issue104 and
PR166. The original Ward condition retains its PR75 Claude Code attribution.

- Inspected main: 96ed5dd0ef900f1f511f68ef41460427bc97c39f.
- Parent scientific packet: 49e9dd7a2ae46c0b26485fc66c6e12b85be8a299.
- Bounded output: n1/research/cliff40_20261126/15/b08_defect/.
- Frozen acceptance: b1ad828db63243a62941cc7416fe970710ffc654.
- First missing estimate: uniform strictness and relative defect response
  for the actual interacting current determinant after complete physical
  integration, together with endpoint signs and trajectory-domain control.

**B08 remains open; accepted Wilson score remains 40.**

The actual interacting result is a nonnegative original-current bound
for the complete signed supersymmetry defect in the determinant. Its
explicit scalar mass term cancels. A separate complete-reference
calculation proves an explicit relative signed-defect bound, including
the first two scaled real mass derivatives. Complete spacetime Gaussian
kernel estimates supply the first two mass derivatives needed in a
source comparison. No uniform third Gaussian derivative is assumed.

## Four results and their domains

| Proof | New statement | Precise scope |
|---|---|---|
| [Complete physical Ward-defect source](strictness/full_ward_defect_adjoint.md) | Full coherent adjoint of the original point-split defect, and the separated physical strip identity with every cubic contact retained. | The actual physical Hilbert space, obtained from an unfixed compact strip with all temporal Haar links and gauge-invariant boundary wavefunctions. No raw gauge-fixed identity on arbitrary boundary vectors is asserted. |
| [Positive original-current defect bound](gram/physical_defect_gram.md) | A nonnegative Gram bound for the signed determinant defect, expressed using only the original complete current and supercurrent correlators. Explicit scalar mass shifts cancel. | The actual interacting law after full integration. This is an inequality, not the missing uniform smallness or response estimate. The 128-state computational fixture is auxiliary. |
| [Spacetime kernels and the identity cubic](saturation/spacetime_two_jet_sources.md) | Complete covariance and first-two-mass-derivative decay, with an exact distinct-color cancellation for the original cubic evaluated at identity links. | The complete identity Gaussian reference and its exact forest image. The identity-evaluated cubic is not an arbitrary-link source or the full compact-reference current. |
| [Explicit reference relative defect](reference/reference_transverse_defect.md) | A full compact-reference mixing bound of power \(N^{-2}\), first two scaled mass responses, and the relative signed-defect bound \(1/99\) at an explicit period threshold. | The complete compact reference, uniformly on bounded original \(N|m|\) windows. No exchange with the prescribed interacting coupling trajectory is made. |

## 1. The actual determinant defect has a positive current-only bound

Keep the original full \(\chi,S_0,T_0,B_0,c_i,\tau_i,s_i,b_i\), with
their original spinor traces \(\ell_1,\ell_2\). The notation
\(\mathcal G^{\Phi,\Psi}(t)\) denotes the existing complete two-source
spinor correlator, with the spatially summed sink first and point probe
second. No source or field coordinate is removed.

For \(\beta=4/g^2>0\), \(|m|\le1/2592\), and separated source strips
\(5\le t\le N-5\), the complete physical source form gives

\[
\begin{pmatrix}
c_2&c_1&s_2\\
c_1&c_2&s_1\\
s_2&s_1&\ell_2(\mathcal G^{\partial_0^cS_0,\partial_0^cS_0})
\end{pmatrix}\ge0.
\]

At the original time \(t=N/3\), this domain holds for \(3\mid N\),
\(N\ge15\). Expanding the determinant and multiplying by \(c_2\)
gives the exact inequality

\[
|c_1s_2-c_2s_1|^2
\le(c_2^2-c_1^2)
\left[c_2\ell_2(\mathcal G^{\partial_0^cS_0,\partial_0^cS_0})
-s_2^2\right].
\]

The bracket is nonnegative. The original Ward identity cancels the
explicit bare mass without dividing by any physical amplitude:

\[
c_1b_2-c_2b_1
=c_1(-s_2-mc_2)-c_2(-s_1-mc_1)
=-c_1s_2+c_2s_1.
\]

Both centered time differences are retained. Temporal translation of
the complete antiperiodic correlator gives

\[
\mathcal G^{\partial_0^cS_0,\partial_0^cS_0}(t)
=-\frac14\left[
\mathcal G^{S_0,S_0}(t+2)-2\mathcal G^{S_0,S_0}(t)
+\mathcal G^{S_0,S_0}(t-2)\right].
\]

Consequently the final actual-model bound is

\[
\boxed{\begin{aligned}
|c_1b_2-c_2b_1|^2
\le{}&(c_2^2-c_1^2)\Bigg\{
-\frac{c_2}{4}\ell_2\left[
\mathcal G^{S_0,S_0}(t+2)-2\mathcal G^{S_0,S_0}(t)
+\mathcal G^{S_0,S_0}(t-2)\right]-s_2^2
\Bigg\}.
\end{aligned}}
\]

The original supercurrent has the opposite coherent adjoint sign from
the current: its displayed selfcorrelator readout is nonpositive, while
this negative second centered difference is the nonnegative divergence
norm. The proof and verifier check both signs.

This uses only the already admitted complete two-current source family.
It does not require a new physical six-fermion source estimate for the
fully integrated expression. Conditional coarse estimates still have
to be integrated on their actual domains.

The complete physical defect identity independently proves

\[
c_2\ell_2(\mathcal G^{B_0,B_0})-|b_2|^2
=c_2\ell_2(\mathcal G^{\partial_0^cS_0,\partial_0^cS_0})-|s_2|^2.
\]

Every two-, four- and six-fermion term on the left is kept before
physical integration. For any real scalar source shift using the
existing counterterm notation \(\mu^0\),

\[
\begin{aligned}
&c_2\ell_2(\mathcal G^{B_0+\mu^0\chi,B_0+\mu^0\chi})
-|b_2+\mu^0c_2|^2\\
&\qquad=c_2\ell_2(\mathcal G^{B_0,B_0})-|b_2|^2.
\end{aligned}
\]

All derivatives of the explicit scalar shift cancel as well. The
implicit interacting mass and coupling responses remain.

## 2. What the inequality supplies for the original determinant

At the original time \(t=N/3\), or more generally \(t<N/2\) within
the separated domain, the prior actual-current theorem and the original
Ward equations give

\[
2(c_1\tau_2-c_2\tau_1)
=c_1\partial_0^c c_1-c_2\partial_0^c c_2+c_1b_2-c_2b_1,
\qquad
c_1\partial_0^c c_1-c_2\partial_0^c c_2\ge0.
\]

The new positive bound therefore controls the exact error in this
determinant comparison. If its right side is at most one quarter of
the square of the current Wronskian, and that Wronskian is strictly
positive, then

\[
\frac{c_1\partial_0^c c_1-c_2\partial_0^c c_2}{4}
\le c_1\tau_2-c_2\tau_1
\le\frac{3(c_1\partial_0^c c_1-c_2\partial_0^c c_2)}4.
\]

These sufficient hypotheses are not established along the interacting
trajectory. They are not a replacement acceptance criterion. In
particular, a small signed defect does not imply a small upper Gram
bound: the direction of the inequality forbids that inference.

Each quadratic amplitude product contains two independently completed
physical integrations. Expanding the squared inequality requires four
independent copies. Passing to raw amplitudes multiplies both sides
of the squared inequality by the same \(Z_N^4\), and both sides of the
unsquared comparison by \(Z_N^2\). The common physical partition cancels.
No additional quantitative partition lower bound is required.

## 3. A strict complete-reference comparison with explicit constants

The reference proof retains all momenta, both thermal images, all
36 clover-plane pairs, the compact harmonic term, and all convolution
contacts. Its exact scalar subtraction is

\[
s_{i,0}+\frac{(1+m)-(1+m)^{-1}}2\,c_{i,0}.
\]

The full zero-spatial harmonic contribution to this expression vanishes
exactly. The remaining complete mass-series estimate gains two spatial
powers and has power \(N^{-7}\). The proof supplies the integer
coefficient bounds, rather than a continuum replacement.

On the existing scaled-mass window \(N|m|\le M\), \(M\ge0\),
for \(3\mid N\), \(N\ge10^6\), \(|m|\le1/2592\),

\[
|A_{\rm ref}|
\le\frac{2\cdot10^{32}(1+M)^3e^M}{N^2},
\]

\[
\frac{|\partial_m A_{\rm ref}|}{N}
\le\frac{8\cdot10^{32}(1+M)^3e^M}{N^2}
\left[1+2\cdot10^{29}(1+M)e^M\right],
\]

\[
\frac{|\partial_m^2 A_{\rm ref}|}{N^2}
\le\frac{64\cdot10^{32}(1+M)^3e^M}{N^2}
\left[1+2\cdot10^{29}(1+M)e^M\right]^2.
\]

Here \(A_{\rm ref}\) is the existing reference current mixing
coefficient; its denominator is nonzero by the prior all-period
reference determinant theorem. The explicit condition

\[
3\mid N,\qquad
N\ge10^{17}(1+M)^2e^{M/2},\qquad |m|\le M/N
\]

implies the mass cap and

\[
\boxed{
\frac{|c_{1,0}b_{2,0}-c_{2,0}b_{1,0}|}
{c_{1,0}\partial_0^c c_{1,0}-c_{2,0}\partial_0^c c_{2,0}}
\le\frac1{99},
}
\]

\[
\boxed{
N^9(c_{1,0}\partial_0^c c_{1,0}-c_{2,0}\partial_0^c c_{2,0})
\ge\frac{99}{1250000}e^{-(2592/2591)M}>0.
}
\]

This proves the reference signed comparison directly. It does not
upper-bound the new Gram expression. A direct signed comparison and
an upper bound on that positive expression are separate sufficient
routes for further interacting work.

The bounded \(N|m|\) window does not by itself cover a bare critical
center of order \(g_N^2=K_0/\log N\). Passing to a recentered mass
requires the actual mass/source matching and complete integration.
The exact fine-mass Gaussian resummation does not identify an arbitrary
retained local mass with that fine-mass image.

## 4. Complete first-two-response spacetime kernels

The spacetime proof keeps every original momentum and image. For the
existing torus distance \(|x-y|_\infty\), it proves throughout the signed
mass cap

\[
\|D_W(1,m)^{-1}(x,y)\|
\le
\frac{2^9 3^6}{(1+|x-y|_\infty)^3}
e^{-|\log(1+m)||x-y|_\infty/2},
\]

\[
\|\partial_mD_W(1,m)^{-1}(x,y)\|
\le
\frac{2^{29}3^{12}}{(1+|x-y|_\infty)^2}
e^{-|\log(1+m)||x-y|_\infty/2},
\]

\[
\|\partial_m^2D_W(1,m)^{-1}(x,y)\|
\le
\frac{2^{49}3^{18}}{1+|x-y|_\infty}
e^{-|\log(1+m)||x-y|_\infty/2}.
\]

The forest transfer keeps all \(81\times81\) endpoint pairs. The
complete original cubic evaluated at identity links has coefficient
price \(1344/\beta\), with 273 monomials per output spinor.
All three fermions in each nonzero monomial have distinct colors.
Every internal Gaussian contraction, including its first two mass
derivatives, vanishes; the full cubic-linear correlation vanishes.

The cubic square retains all fifteen six-field Wick pairings and every
source endpoint. Its fully crossing surviving contribution and first
two mass responses obey the explicit bound in the component proof.
At arbitrary links, the adjoint transports prevent this distinct-color
argument. Also the original clover current vanishes at identity links:
this cubic supplier alone is not the complete compact-reference current
or the interacting source-factor error.

## Verification and independent review

| Component | Author | Distinct internal AI reviewer | Read-only exact checks |
|---|---|---|---:|
| Complete physical defect | b08_determinant_signal | /root | 33,557 |
| Positive current bound | /root | b08_determinant_signal | 176 |
| Spacetime and identity cubic | b08_connected_saturation | b08_reference_response | 39,051 |
| Explicit compact-reference comparison | b08_reference_response | b08_connected_saturation | 1,018 |

The count is 73,802, including the strictness component's certificate
comparison. Each component also has an analytic proof and a hash-pinned
review. The exact checks are algebraic and finite-fixture verification,
not a proof-assistant certification or a numerical verification of a
uniform interacting theorem. All 128 states and 13,440 nonzero current
matrix entries in the auxiliary Gram fixture are retained.

[reproduce.py](reproduce.py) runs all four frozen verifiers with the
read-only option. The final integration review identifies its own
reference authorship and relies on the separate saturation-agent review
for that component. Reviews are internal AI reviews, not external human
refereeing.

## Remaining original B08 requirements

Uniform interacting strictness, a suitable complete relative defect
estimate and its physical first response, endpoint signs, and the
trajectory-domain bounds remain open. An inequality cannot be
differentiated to obtain a derivative bound.

Original RC holds its prescribed bare coupling fixed. Fixed-output
RC' instead requires the actual compensated direction

\[
\left.\frac{d\mathfrak m}{dm}\right|_{\beta_0=\bar\beta}
=
\partial_m\mathfrak m
-\frac{\partial_m\beta_0}{\partial_\beta\beta_0}
\,\partial_\beta\mathfrak m.
\]

The RC' formula presupposes the actual output coordinate and
\(\partial_\beta\beta_0\ne0\), which must hold on the claimed domain.
The two conditions remain distinct. The Gaussian first-two-response
bounds do not yet control this interacting derivative. Full C15 is not
introduced as a prerequisite for a sufficient direct B08 proof.
