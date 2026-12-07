# B02: transverse full-Haar Pf-weighted sublevel bounds near the coherent high pole

This follows the alternating coherent Cartan example with a genuine native high Schur zero at charged-periodic resonance. It answers two different questions. On a genuine *unfrozen product-Haar chart* we obtain a conservative local Pf-weighted inverse tail, with cutoff-dependent constants. On a commuting four-knob slice the sharp deterministic radial zero has better integrability, but that sharper number is not an ambient Haar claim.

## Full-Haar seam and exact fourth-order physical Pf direction

Keep the actual finite lattice with original Wilson and collar weight, antiperiodic spin line, fixed small commensurate coherent angle, and the actual product Haar on its gauge links; in particular every seam link may vary independently. Let \(S\) be the collection of temporal links crossing the chosen cut and choose \(e_0\in S\). Replace their coordinates by
\[
 g=U_{e_0},\qquad V_e=g^{-1}U_e\quad(e\in S\setminus\{e_0\}).
\]
The exact product Haar remains \(dg\prod_{e\ne e_0}dV_e\), by successively left translation at fixed \(g\). Other links are unchanged independent coordinates *before weighting*. At the coherent base all \(V_e=I\). In \(g\), write locally \(g=\exp(\varphi T)g_{\perp}\), for the fixed coherent Cartan generator \(T\) and a local section of the left-circle orbit quotient. Haar disintegrates into exact uniform circle angle times quotient measure; local coordinate densities can equivalently be taken bounded. Holding \(g_\perp,V,\) and all the remaining links fixed, varying \(\varphi\) multiplies every seam link on the left by the same Cartan rotation. At the base this is exactly the charged temporal holonomy detuning computed in the pole construction. Away from the base, the other links need not be Cartan, translation invariant or have any frozen directions. The chart is full dimensional with the actual product-Haar density.

Let \(F(\varphi,\xi)=p_0(U)=\operatorname{Pf}(CD(U))\), with its usual real physical orientation, where \(\xi\) collects all actual transverse coordinates. The strict collar and Wilson gap at the base persist in a product neighborhood. The local Wilson sign via its gapped resolvent and the Pfaffian polynomial show that \(F\) is real analytic there. It is nonnegative: use the physical positive-mass orientation and the limit \(m\downarrow0\). On the coherent detuning line the eight complex soft singulars are all comparable to \(|\varphi-\varphi_0|/N\), and the hard singulars stay positive at this cutoff. Since \(p_0=\prod_i\sigma_i^{1/2}\), the analytic real function has exactly a fourth-order zero:
\[
 F(\varphi,\xi_0)=c_N(\varphi-\varphi_0)^4+O_N((\varphi-\varphi_0)^5),\qquad c_N>0.
\]
In particular its fourth angular derivative is positive. By continuity choose a full coordinate product \(I_N\times B_N\) of positive Haar measure in which this derivative is bounded below by \(c_N'>0\) everywhere, and on which all the original strict-collar conditions hold. This choice may shrink with \(N\); the other coordinates do not become frozen or discrete.

For each fixed \(\xi\in B_N\), the one-dimensional divided-difference estimate on \(I_N\) is
\[
 |\{\varphi:0\le F(\varphi,\xi)\le s\}|\le C(s/c_N')^{1/4}.
\]
Indeed, a measurable sublevel subset of length \(m\) contains five points with successive gaps at least \(m/10\) (use ordered measure quantiles or greedy removal). Its fourth divided difference is at least \(c_N'/4!\) by the real mean value theorem, and is at most \(C s/m^4\) from its five values. This estimate is uniform in the transverse coordinates of the chart. Integrating the actual Haar disintegration and multiplying by the bounded original Wilson/collar weight \(w_\beta(U)\) gives, for the physical massless numerator,
\[
 \int_{I_N\times B_N}\! w_\beta\,p_0\,1_{\{p_0\le s\}}\,dU \ \le\ C_{N,\beta}\,s^{5/4}.       \tag{1}
\]
This uses the native unnormalized positive Pfaffian weight, not a substituted charged phase density or an assertion that Gibbs variables in that fiber are independent. A fixed finite-\(N\) positive vacuum normalization can be divided out if desired. The constants and chart size have not been bounded uniformly in cutoff.

## Consequence for physical inverse and actual compressed-high inverse

At each invertible configuration, native normalized overlap is normal, \(0<D^\dagger D\le I\), and the usual quaternionic doubling and chiral GW pairing give at least four complex copies of any singular value in \((0,1)\): each chirality at a given nonzero subunit singular is antiunitarily doubled and \(D-D^\dagger\) identifies the two chiral pieces. Therefore \(p_0\le\sigma_{\min}(D)^2\) (also tautological at \(\sigma_{\min}=1\)). For any orthogonal high complement \(R\), the actual compressed \(D_R=RDR|_R\) satisfies
\[
 \operatorname{Re}D_R=R D^\dagger D R|_R,\qquad
 \sigma_{\min}(D_R)\ge \sigma_{\min}(D)^2
\]
by the real quadratic form. This assertion does not substitute \(R D^{-1}R\) for the high inverse. It gives from (1), for \(\lambda\ge1\),
\[
 \begin{aligned}
 \int_{I_N\times B_N} w_\beta p_0\,1_{\{\|D^{-1}\|>\lambda\}}\,dU
   &\le C_{N,\beta}\lambda^{-5/2},\\
 \int_{I_N\times B_N} w_\beta p_0\,1_{\{\|D_R^{-1}\|>\lambda\}}\,dU
   &\le C_{N,\beta}\lambda^{-5/4}.
 \end{aligned}
\]
True kernel configurations in this chart are bare Haar-null by the sublevel estimate and have zero vacuum weight, although their raw Pf minors are not all zero. These are actual local inverse-moment lower guarantees up through powers \(r<5/2\) and \(r<5/4\), respectively, with cutoff-dependent constants. No precise residue of a particular ordered RP insertion or ambient large-\(N\) probability is obtained. In particular a squared gap loss in the general compression step is not silently dropped.

## Deterministic four-knob comparison (distinct from the previous full-Haar chart)

Within the exactly commuting alternating family, add small common Cartan spatial phases \(u_1,u_2,u_3\) in the three directions, and vary the common temporal holonomy detuning \(\eta\). At the escaping tuned raw momentum use effective \(\delta=(u_1,u_2,u_3)\), and fold the actual temporal \(p,p+\pi\) with \(p=\eta/N\) in the lowest pair. At \(\delta=0\) the literal folded inverse-free overlap differs from the corresponding free folded overlap by \(O(t^2|p|)\) as proved by the exact commuting Wilson block decomposition. In a small \(\delta,p,t\) box the mixed \(\delta,t\) derivatives of this difference are uniformly bounded by the fixed-dimensional gapped sign resolvents; at \(t=0\) the difference is identically zero. Thus the difference is bounded by
\[
 C(|t|\,|\delta|+t^2|p|).
\]
For small fixed \(t\) this is relative to the free lower singular bound \(c\sqrt{|\delta|^2+p^2}\). Singular-value perturbation, for the four soft slots per charge, gives upper and lower constants times \(\sqrt{|u|^2+(\eta/N)^2}\). Their eight complex slots are isolated from the other modes on a small box at fixed cutoff. The physical Pfaffian on this four-knob slice therefore has a fourth-order **radial** vanishing proportional to \((|u|^2+(\eta/N)^2)^2\) with fixed-cutoff hard factor, and the tuned inverse is of first radial order. Lebesgue integration over these four knobs alone would give threshold \(r<8\) for \(p_0\|D^{-1}\|^r\). This last statement deliberately does not replace the actual transverse Haar integration by four knobs: arbitrary transverse perturbations can split the soft quaternionic spectrum, and the verified full-Haar bound is the earlier derivative estimate.

The construction uses the literal independent link measure with bounded one-angle density only locally, and the exact Pfaffian rather than a bare singular covariance. It does not close the physical reflection-positivity gate or alter the assessed score.


## Optional explicit polynomial chart with the hard Pfaffian factored out

At the commensurate alternating coherent zero all positive singulars of the full operator are at least \(c_t/N\). For the sign-changing longitudinal window use the folded \((\delta,p)\) comparison; only the tuned zero itself is removed, and every other discrete longitudinal or temporal detuning is at least \(c/N\). The transverse signed estimate gives the same bound in the remaining nonzero-transverse blocks. On the sign-definite longitudinal modes use the minimum sine except at the endpoints \(0,-t\); these are uniformly controlled by the isolated-layer time transfer (interchanging occupied/unoccupied slices and reversing the angle for the endpoint \(-t\)), and the neighborhood of a spatial doubler is controlled by its positive Wilson term. Thus the positive hard floor used here is on the native full operator, not just on the selected fold.

Write \(p_{\rm red}>0\) for the product of the hard reference singulars to power \(1/2\). Choose linear analytic local coordinates for the collective angle and all transverse variables as above, complexified using inverse transport on backward links. In a max-coordinate complex polydisc of radius \(\Delta=c_tN^{-5}\), the actual Wilson sign has bounded contour resolvents and
\(\|D-D_*\|\le C\Delta\) independently of the number of link variables, by the fixed stencil degree and the max chord. Each seam link is the product of the common coordinate \(g\) and a bounded local coordinate \(V_e\), so the coordinate-to-link Lipschitz constant does not grow with the number of seam links. In a constant unitary congruence basis of the charge-skew matrix \(C D\), split its reference 8-dimensional kernel and orthogonal complement. Skewness makes both off-diagonal reference blocks zero. The hard block keeps inverse norm \(O_t(N)\). Its relative Pf determinant is bounded by \(\exp(C_t \,N^4N\Delta)=O_t(1)\): use the logarithm of its identity-relative inverse perturbation and the dimension bound. The 8-slot exact skew Schur block has norm \(O_t(\Delta+N\Delta^2)=O_t(\Delta)\). Thus the holomorphic function \(p_0/p_{\rm red}\), whose orientation is fixed at the real boundary according to the massive convention, obeys
\[
 |p_0/p_{\rm red}|\le C_t\Delta^4
\]
throughout this small complex box. The reference hard Pf has precisely modulus \(p_{\rm red}\), since the congruence is unitary and the nonzero singulars of \(CD_*\) and \(D_*\) coincide.

On the coherent angle at the real base, the sharp detuning gives \(\partial_\varphi^4(p_0/p_{\rm red})\ge c_tN^{-4}\). Cauchy controls its fifth angular derivative by \(C_t/\Delta\). To control changes in an arbitrary transverse direction, restrict the remaining coordinates to a complex line \(\zeta\hat\xi\) with \(\|\hat\xi\|_\infty=1\), and use two-variable Cauchy on this line and the collective angle. Its mixed \(\partial_\zeta\partial_\varphi^4\) bound is again \(C_t/\Delta\), with no coordinate-count loss. Therefore the normalized fourth derivative is at least \(c_t N^{-4}\) throughout a sufficiently small real product chart of max radius \(c_tN^{-9}\). Applying the genuine Haar disintegration and divided-difference argument there yields a quantitative normalized-fiber **bare** bound
\[
 |\{\varphi:\ p_0/p_{\rm red}\le s\}|\ \le\ C_tN\,s^{1/4}
\]
at fixed allowed transverse coordinates, with the unnormalized angle length on the left. This controls a deliberately tiny polynomial chart of the native measure. It gives no product-volume lower or \(Z_0\)-normalized thermal prevalence; \(p_{\rm red}\) is an exact deterministic hard reference factor, not approximated by one.
