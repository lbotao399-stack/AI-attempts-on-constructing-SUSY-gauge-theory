# Native Ward estimators: an extensive second-moment bound before sign sampling

Use the independent [temporal-forest proposal](WARD_NATIVE_ACCEPTED_PAIR_CONFIDENCE_ENVELOPE.md) with the full gauge-invariant recipient Fourier/source summation, oriented Pfaffian, complete AP seam, and original heavy mass \(m=-1/2\). Let \(\beta=4\log N\), \(S=S_{\rm kept}+S_{\rm drop}\), where the retained terms are the non-wrap time-space plaquettes. The independent proposal is \(\Pi_\beta\propto e^{-\beta S_{\rm kept}}dU\), with exact gauge normalizer \(Q_\beta=z_\beta^{3(N^4-N^3)}\) from the triangular Haar variables. Residual temporal seam holonomies remain independent Haar under this proposal, not set equal to identity. For any bounded real **undivided native** raw mark \(C\) let \(B\ge\sup |C|\). Its full gauge integral, including all omitted plaquettes, is
\[
 \frac{\int e^{-\beta S} C\,dU}{BQ_\beta}=\mathbb E_{\Pi_\beta}Y_C,\qquad
 Y_C=e^{-\beta S_{\rm drop}}C/B .
\]
There is no accepted-list omission in this formula.

## Pure likelihood moments from an extensive conditional grid

Write \(Z(x)=\int_{S^3}e^{xq_0}dH(q)\), so \(z_x=e^{-x}Z(x)\). For every independent proposal draw choose the same deterministic link grid: all direction-1 spatial links, all longitudinal and third spatial positions, transverse positions \(y=0,2,\ldots,2(\lfloor N/2\rfloor-1)\), and times \(t=0,2,\ldots,2(\lfloor N/2\rfloor-1)\). This is valid on the original spatial cycles including odd \(N\); the retained temporal chains are open. Denote by \(J=N^2\lfloor N/2\rfloor^2\) its size. For each chosen link mark the spatial \(12\) plaquette rooted at that link. These distinct omitted plaquettes contain exactly one chosen link each: the other parallel link has coordinate \(y+1\), which is unselected, and the two remaining edges have direction 2.

Condition on every link outside this grid in temporal forest gauge. The proposal on the chosen links now factors, since a retained plaquette joins only neighboring times on the same spatial link line. The exact factor for \(u_e\in S^3\) is \(e^{\lambda_e\cdot u_e}dH/Z(|\lambda_e|)\) with \(|\lambda_e|\le2\beta\), including boundary sites where only one retained term contributes. The marked spatial plaquette contributes \(1-v_e\cdot u_e\) for a unit quaternion \(v_e\) determined solely by the exterior. For any \(q>0\) the corresponding conditional weight factor is
\[
 e^{-q\beta}\frac{Z(|\lambda_e+q\beta v_e|)}{Z(|\lambda_e|)}
 \le \rho_q:=e^{-q\beta}\frac{Z((2+q)\beta)}{Z(2\beta)} .
\]
Here \(Z\) is increasing on \([0,\infty)\) by pairing opposite scalar parts, and \(Z(x+c)/Z(x)\) is increasing in \(x\) by log convexity. All other omitted deficits are nonnegative. Dropping **only those deficits in this upper bound**, not in the estimator, multiplying independent factors and integrating the proposal exterior prove
\[
 \mathbb E_{\Pi_\beta}e^{-q\beta S_{\rm drop}}\le \rho_q^J,\qquad
 \mathbb E_{\Pi_\beta}|Y_C|\le \rho_1^J,\qquad
 \mathbb E_{\Pi_\beta}|Y_C|^2\le \rho_2^J .
\]
These are bounds on an actual gauge average under the exact independent proposal; no sea replacement or mean-field value of any staple enters.

For an explicit outward bound, set \(x=2\beta\). The exact positive radial integral for \(z_x\) is a common constant times
\[
 x^{-3/2}\int_0^{2x}e^{-u}\sqrt u\sqrt{1-u/(2x)}\,du .
\]
For \(0\le v\le1\), \(1-v/2-v^2/2\) lies between zero and \(\sqrt{1-v}\), as seen by squaring. For \(v>1\) the polynomial is negative. Thus dividing the integral by \(\Gamma(3/2)\) encloses it in \([1-3/(8x)-15/(32x^2),1]\). Since \(x\ge 8\log36>28\), exact rational comparisons then give \(\rho_1< 14/25\) and \(\rho_2<9/25\). In particular \(J=419904\) at the actual \(N=36\) cutoff; no integration of the retained Pfaffian polynomial on the whole grid is required for this likelihood bound.

## Proposal-conditional paired estimator: integrate weight times mark

For a fixed physical neighboring temporal pair of direction-1 spatial links, or a pair chosen independently of the sample, freeze its exterior \(E\). Let \(\sigma_{\rm kept}\) and \(\sigma_{\rm full}\) collect precisely all retained or all original deficits that depend on this pair; set \(S_{\rm drop}^E=S_{\rm drop}-(\sigma_{\rm full}-\sigma_{\rm kept})\), a nonnegative frozen sum. Conditional expectation under the **proposal**, as opposed to averaging a mark under the target and leaving the fluctuating proposal ratio outside, gives
\[
 Y_C^{\rm RB}(E)
 = \frac{e^{-\beta S_{\rm drop}^E}}{B}
 \frac{\int e^{-\beta \sigma_{\rm full}} C\,dH_{\rm pair}}
      {\int e^{-\beta \sigma_{\rm kept}}dH_{\rm pair}} .
\]
Both the signed numerator and the positive denominator may be integrated by the [native paired disk moments](WARD_NATIVE_PAIRED_DISK_GRAM.md), including nonparallel staples; the denominator has no fermion insertion. Equivalently this is the true conditional full-Wilson mark times the exact conditional likelihood ratio. It is the \(L^2(\Pi_\beta)\) projection of the complete weighted mark and satisfies \(|Y_C^{\rm RB}|\le 1\), \(\mathbb E|Y_C^{\rm RB}|^2\le \rho_2^J\), both without fieldwise Pfaffian division. Pairing the two histories for the central orientation still requires independent draws or an exact distinct-draw statistic; the sole role of this local projection is to reduce fluctuations in each original one-history mark.

More precisely for a common raw vector \(F\) and any fixed direction \(w\), apply the projection to \(C=w^\top F\) and bound it using a certified envelope \(B_w\ge\sup |w^\top F|\) for the **combined projected polynomial**, not an artificially nonnegative source. This preserves cancellation before taking an absolute bound. It can also be used with a held-out frozen pilot direction. With \(n\) independent proposal draws, deterministic per-draw arithmetic error at most \(\varepsilon_{\rm ar}\) in the above normalized units, and confidence failure probability \(\eta\), the Bernstein radius for one such raw mean is
\[
 \varepsilon_{\rm ar}+\sqrt{\frac{2\rho_2^J\log(2/\eta)}{n}}
                 +\frac{4\log(2/\eta)}{3n}.
\]
Use a union bound for the measured contrast family and include the original signed vacuum. The bound is an exponential improvement in the known squared **absolute** envelope in these proposal units over the bare \(|Y_C|\le1\) argument; it is not a lower signal bound. To certify a propagated sign, the directed sampling interval must still resolve the signed mean at that native scale. In particular the compact reference or tiny local conditional variance does not give the required exterior contrast. No true \(N=36\) sign or uniform heavy sign follows from these upper bounds.

[Exact grid, radial-envelope and signed weighted-projection replay](check_ward_native_proposal_likelihood_moments.mjs).
