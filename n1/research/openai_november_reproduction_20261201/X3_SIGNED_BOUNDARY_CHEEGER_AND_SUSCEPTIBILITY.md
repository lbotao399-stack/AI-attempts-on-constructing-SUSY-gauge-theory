# Native coarse boundary susceptibility and signed multiscale Cheeger bounds

Use the original Gauss-projected AP half-cycle bridge of X3_CURVATURE_GLUINO_THERMAL_TRIAL.md. The local multiplication curvature frame and all its scalar trial reweightings remain in that real self-adjoint odd physical algebra. The physical transfer, ordinary AP trace, both thermal arcs and complete Majorana normalization are unchanged. This is a quantitative reduction for that trial class, not an interacting verification of odd overlap.

## Exact signed boundary operator and an overlap-sensitive finite trial

Let \(\mu\) be the true thermal boundary marginal, \(\lambda(dx,dy)=\mu(dx)P(x,dy)\) the symmetric positive two-slice bridge, and \(c(x,y)\in[-1,1]\) its exact curvature-frame contraction. Restrict to the closed subspace of real scalar amplitudes \(b\) measurable in chosen retained gauge-invariant coarse variables and supported where the frame exists. Define \(\mathsf B\) on this subspace by its bilinear form
\[
 \langle a,\mathsf Bb\rangle_\mu=\int a(x)c(x,y)b(y)\,d\lambda(x,y).
\]
Equivalently compress the native signed transition by actual \(\mu\)-conditional expectation. It is self-adjoint, \(0\preceq\mathsf B\preceq I\): the first inequality is the exact physical midpoint Gram, the second the thermal commutator loss. It does **not** follow that \(\mathsf B\) is a nonnegative pointwise Markov transition. Write \(D=I-\mathsf B\), \(\ell\) for the actual equal-time source overlap functional restricted to this subspace, and \(C=C_{VV}(0)\). The exact criterion for a strictly positive sharp mixed lower is existence of \(b\) with
\[
 |\langle b,\ell\rangle|^2>C\,\langle b,Db\rangle.
\]
With \(D^+\) interpreted spectrally including \(+\infty\) when the \(\ell\)-measure charges the kernel, the optimal feasibility ratio is the **native susceptibility**
\[
 \mathscr S=\|D^{-1/2}\ell\|^2
      =\sum_{j\ge0}\langle\ell,\mathsf B^j\ell\rangle.
\]
The equality follows from monotone spectral geometric series; all summands are nonnegative despite signed coordinate transitions. Cauchy–Schwarz with \(D^{1/2}\) gives the upper feasibility ratio, and taking truncated inverse spectral trials gives equality. No inverse of the physical transfer is involved. Repeated powers here are an auxiliary same-normalization boundary operator, not a claim that \(j\) repetitions equal \(j\) physical RG steps.

A finite constructive test is \(Q_M=\sum_{j=0}^M\mathsf B^j\), \(b_M=Q_M\ell\), \(S_M=\langle\ell,b_M\rangle\). Since \(Db_M=(I-\mathsf B^{M+1})\ell\), its loss is at most \(S_M\), and \(\|b_M\|^2\le(M+1)S_M\). Therefore \(S_M>(1+\delta)C\) at a **fixed** finite \(M\) proves a uniform physical lower: \(\rho^2\ge(1+\delta)/(M+1)\) and \(\epsilon\le\rho^2/(1+\delta)\) in the sharp mixed midpoint criterion. If \(M\) grows one must separately bound \(\|b_M\|^2/C\) or the normalized overlap may disappear. A spectral \(\delta\) infinitesimal in \(N\) does not count as physical progress. In fact if \(\mathscr S/C\le1+\delta\), the best sharp lower fraction any scalar trial can certify is at most \(\delta/(1+\delta)\). To obtain this upper limit write \(a=\rho^2\le(1+\delta)\epsilon\); maximizing the sharp mixed expression for fixed \(a\) uses \(\epsilon=a/(1+\delta)\), and the resulting amplitude is
\[
 \sqrt{a/(1+\delta)}\big(\sqrt{1+\delta-a}-\sqrt{1-a}\big),
\]
monotone in \(a\in[0,1]\). This precisely distinguishes a small positive trial result from a uniform fraction of the original \(N^3 Z_Ns_N\) current.

## Signed Cheeger obstruction with actual fermion killing

Write \(d\omega=|c|d\lambda\), \(\sigma=\operatorname{sgn}c\), \(k(x)=\mathbb E_\lambda[1-|c|\mid x]\). The exact Dirichlet is
\[
\mathcal D(b)=\tfrac12\int (b(x)-\sigma b(y))^2d\omega+\int kb^2d\mu .
\]
For a measurable region \(A\) and a sign field \(\tau:A\to\{\pm1\}\), define its cap as the cost of its signed indicator:
\[
 \mathrm{cap}(A,\tau)=\omega(A,A^c)
       +2\int_{A\times A}1_{\tau(x)\ne\sigma(x,y)\tau(y)}d\omega
       +\int_Ak\,d\mu .
\]
The internal integral counts ordered edges; its coefficient 2 corresponds exactly to a difference of magnitude 2 and the \(1/2\) quadratic factor. Let \(h=\inf \mathrm{cap}(A,\tau)/\mu(A)\) over admissible coarse sets/signs of nonzero measure (and zero amplitudes on forbidden frame-zero sites). Then
\[
 \frac{h^2}{2}\|b\|_\mu^2\le \mathcal D(b),\qquad
 \inf_{b\ne0}\mathcal D(b)/\|b\|_\mu^2\le h.
\]
For the lower bound use level sets \(A_t=\{|b|^2>t\}\) and \(\tau=\operatorname{sgn}b\). On aligned edges the layer integral of squared signed-indicator difference is \(||b_x|^2-|b_y|^2|\), exactly \(|b_x-\sigma b_y|(|b_x|+|b_y|)\). On mismatched edges it is \(||b_x|^2-|b_y|^2|+4\min(|b_x|^2,|b_y|^2)\), at most the same latter product since \(|b_x-\sigma b_y|=|b_x|+|b_y|\). Killing integrates to \(\int kb^2\). Thus \(h\|b\|^2\) is at most the integrated layer cap, at most
\[
 \sqrt{\mathcal D(b)}
 \sqrt{\tfrac12\int(|b_x|+|b_y|)^2\,d\omega+\int kb^2d\mu}
 \le \sqrt{2\mathcal D(b)\|b\|^2}.
\]
The last inequality uses the exact \(\omega\) marginal \((1-k)\mu\). The upper inequality is the direct indicator trial. This proof works for continuous retained kernels and sign-frustrated loops, not merely a discretization.

To make the obstruction selective in the actual source, partition the retained variables into cells \(A_j\). Drop cross-cell edges (nonnegative), keep genuine \(k\), and define local \(h_j\) by the same cap within \(A_j\), treating omitted edges as absent, not as additional killing. The row degree remains \(\le1-k\), so the proof gives \(D\ge\sum_j h_j^2 1_{A_j}/2\) as an operator form. One may combine several such operator bounds by convex averaging, or combine each with the direct \(D\ge k\) bound; taking a pointwise maximum across different bounds is not generally justified without another decomposition. For one partition this yields
\[
 \mathscr S\le \sum_j \frac{2\|\ell\,1_{A_j}\|_\mu^2}{h_j^2}.
\]
If the right side stays below \(C(1+\delta)\), this trial family cannot certify a larger fraction than \(\delta/(1+\delta)\). Low conductance in cells with absent or negligible source has no automatic value. Conversely a single signed indicator is a sufficient trial whenever \(|\int_A\tau\ell\,d\mu|^2>C\,\mathrm{cap}(A,\tau)\) with a uniform normalized margin. This is a direct genuinely gauge-integrated multiscale conductance/occupation test. Ordinary gauge conductance omitting the sign-frustration and killing terms does not control it.

## Exact spectrum diagnostic: maximal gauge heatbath remains compatible with complete screening

Tensor any reversible positive gauge transfer with a two-state parity mismatch \(T_{\rm odd}=\operatorname{diag}(1,q)\), \(q=e^{-c_0/\beta}\), and take a constant parity flip curvature-frame analog. For a maximal gauge heatbath take the gauge transfer to be rank one with the reference measure as thermal marginal (or approximate it by strictly positive transfer eigenvalues). The same native half-cycle yields constant \(c=\alpha=2q^{N/2}/(1+q^N)\), \(\mathsf B=\alpha P_{\rm gauge}\); hence \(k=1-\alpha\). A normalized source entirely along the constant amplitude has \(\|\ell\|^2=C\) and \(\mathscr S/C=1/(1-\alpha)\), so the best certifiable fraction is at most \(\alpha\), attained by the actual constant trial. As \(\alpha=\exp[-\Theta(N/\beta)]\), even perfect gauge conductance and equal-time overlap leave exponential screening. This is a structural negative control, not a calculation of the actual interacting parity loss. Any genuine multiscale proof must show a uniform excess susceptibility from actual thermally matched fermionic occupations, not just improve gauge mixing.


## Dual signed flow certificate for a native obstruction

For the same exact bridge define \((\nabla_\sigma b)(x,y)=b(x)-\sigma(x,y)b(y)\). Orient a real trial flow \(J\) by \(J(y,x)=-\sigma(x,y)J(x,y)\), and attach a sink variable \(u\) where \(k>0\). The pairing of the flow with this gradient, in edge measure \(d\omega/2\), is
\[
 \tfrac12\int J\,\nabla_\sigma b\,d\omega
   =\int b(x)\operatorname{div}_\sigma J(x)\,d\mu(x),
 \qquad
 \operatorname{div}_\sigma J(x)=\int J(x,y)\,d\omega(x,dy)/d\mu(x).
\]
This formula follows from symmetry of \(\omega\) and the precise signed orientation; the division denotes the conditional edge kernel. For the coarse trial space the divergence equation need only hold weakly against all retained \(b\), i.e. after actual conditional compression. Then the exact variational dual is
\[
 \mathscr S=\inf_{J,u:\ \operatorname{div}_\sigma J+ku=\ell}
 \left(\tfrac12\int J^2d\omega+\int k u^2\,d\mu\right),
\]
with infimum \(+\infty\) if no finite square-integrable realization exists. The forward upper bound is Cauchy–Schwarz applied to the gradient and killing spaces together. For equality complete the range of \(b\mapsto(\nabla_\sigma b,b)\) with its energy norm in \(L^2(\omega/2)\oplus L^2(k\mu)\) and use Riesz for the bounded functional \(b\mapsto\langle b,\ell\rangle\) when \(\mathscr S<\infty\). The minimizing representative automatically has the specified signed edge orientation (the range does). Thus the project can certify an obstruction by an explicit approximate Ward/heatbath divergence plus a genuine killing term with same-normalization total squared cost \(\le(1+\delta)C\), without estimating a global Cheeger minimum. Such a flow must be constructed in the *actual* phase-sensitive boundary bridge; merely finding a pure Wilson flow does not establish the required weak divergence identity or energy. The forward trial/complement statements do not assert that such a flow has been found in the interacting lattice.

The exact replay check_X3_signed_boundary_cheeger_and_susceptibility.mjs passed 152,076 signed layer-cap, degree and susceptibility-polynomial assertions. It tests identities and inequalities, not the value of the interacting susceptibility.

Independent analytic inspection confirmed the signed cap, spectral feasibility threshold and dual weak divergence. The actual interacting susceptibility and original X3 lower remain open.