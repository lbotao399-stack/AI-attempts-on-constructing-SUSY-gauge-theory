# Moving-cap sharp marked Wilson rejection bound

Fix \(k\) active \(SU(2)\) bonds and any exterior, with the actual conditional Wilson law \(dW=e^\Phi\,dH/Z\), Haar probability \(H\) on \(G=(SU(2))^k\), and \(\Phi=\beta\sum_{\square:\, \square\cap B\ne\emptyset}\operatorname{ReTr}(U_\square)/2\). Use every plaquette exactly once, including plaquettes with multiple active links. Suppose \(A=\sum_j\lambda_j|p_j|\) is nonzero with \(\lambda_j>0\) and the real raw native \(p_j\) of degree at most \(d_i\) in quaternion \(i\). Set \(D=\sum_i d_i\). The explicit stereographic coefficient envelope \(M\) from WARD_NATIVE_ABSOLUTE_MARK_POLYLOG_ACCEPTANCE satisfies the improved guarantee
\[
\frac{\mathbb E_W A}{M}\ \ge\ c_{k,\mathbf d}(1+\beta)^{-D}.
\]
This removes the Haar-volume loss \(3k/2\) for **arbitrary** frozen exteriors, including zero or competing staples. It is sharp over the stated polynomial class even on one bond. It does not claim that a specific native marked polynomial attains the worst exponent.

## Move the cap against the actual Wilson law

Write \(q(v)=(1-|v|^2,2v)/(1+|v|^2)\). For each \(x\in G\) let \(xq(v)=(x_iq(v_i))_{i=1}^k\) and put \(n=3k\), keeping \(v\in\mathbb R^n\). The differential of \(\Phi(xq(v))\) at zero is a real linear functional \(L_x(v)\). For \(|v|\le 1\), Taylor along \(t\mapsto xq(tv)\) gives
\[
\Phi(xq(v))\ge \Phi(x)+L_x(v)-C_k\beta|v|^2.
\]
Indeed, each quaternion factor and its inverse stays of norm one; its first and second derivatives in \(t\) are \(O(|v_i|)\) and \(O(|v_i|^2)\) uniformly. A plaquette's second derivative is bounded by \(C(\sum_{\text{active occurrences in }\square}|v_i|)^2\). Summing uses at most six plaquettes incident to each bond in four dimensions. This does not use flatness, factorization or a special sign.

Choose \(r=(1+\beta)^{-1/2}\) and retain only the half-ball \(|v|\le r,\ L_x(v)\ge0\). The exponent throughout it is at least \(\Phi(x)-C_k\). A constant-form \(L_x=0\) may use any such half-ball. For every center and such half-ball,
\[
\int_{|v|\le r,\ L_x(v)\ge0} A(xq(v))\,dv
\ \ge\ c_{k,\mathbf d}\,r^{n+2D}\sup_G A.
\]
To verify this uniformly over half-ball orientations, write \(v=rz\) and use the exact polynomials \(Q_{j,x}(v)=p_j(xq(v))\prod_i(1+|v_i|^2)^{d_i}\). Every monomial, divided by the rational denominators, has global supremum \(\le1\) (and the omitted stereographic points are covered by continuity). Thus \(\sup|p_j|\le r^{-2D}\|Q_{j,x}(r\,\cdot)\|_{\mathrm{coeff}}\). Inside each unit half-ball \(\nu\cdot z\ge0\) there is an axis-aligned cube \(\nu/2+[-1/(4\sqrt n),1/(4\sqrt n)]^n\). Uniform coefficient-\(L^1\) equivalence follows from the fixed cube version (for example, bounded product Legendre basis), substitution, and the bounded inverse translation coefficients since \(|\nu/2|\le1/2\). The denominators on the local ball are at most \(2^D\). Sum the rowwise inequalities with positive weights, using \(\sum_j\lambda_j\sup|p_j|\ge\sup A\). This argument allows any order of zeros at the mode and never cancels signed rows.

Let \(K_r=\{q(v):|v|\le r\}\subseteq G\). Product Haar in these coordinates has density bounded above and below on the unit ball, uniformly in \(x\). The lower estimate above and the retained Wilson half-ball yield
\[
\int_{xK_r}e^{\Phi(y)}A(y)\,dH(y)\ \ge\ c_{k,\mathbf d}\,r^{n+2D}e^{\Phi(x)}\sup_G A.
\]
Now integrate over **every** \(x\) with Haar, rather than choosing a Wilson maximizer. By Haar invariance and Fubini the left side equals \(H(K_r)\int e^\Phi A\,dH\): for each \(y\), the centers are \(x\in yK_r^{-1}\). Use \(H(K_r)\le C_k r^n\) and \(\int e^\Phi dH=Z\). Thus \(\mathbb E_W A\ge c_{k,\mathbf d}r^{2D}\sup A\). The fixed-chart envelope has \(M\le C_{k,\mathbf d}\sup A\) by integrating each numerator's coefficient estimate on the same fixed cube, summing before taking the supremum. This proves the bound.

## Sharp example and conditional dynamics

Single-link \(W_h\propto e^{h q_0}\), with \(h=6\beta\) attained by the all-identity exterior, and \(p=(1-q_0)^d\) have \(\sup |p|=2^d\). The law of \(Y=1-q_0\) is proportional to \(e^{-hY}Y^{1/2}(2-Y)^{1/2}\) on \([0,2]\). Numerator upper bound \(\sqrt2\,\Gamma(d+3/2)h^{-d-3/2}\) and a matching denominator lower bound by integration on \([1/(2h),1/h]\) show \(\mathbb E Y^d=O_d(h^{-d})\). This proves no uniform better power than \(d\) for any pointwise envelope on this polynomial class. Widely separated active links with no shared plaquette multiply this example, giving the sharp power \(D\) for arbitrary fixed \(k\).

For an adjacent coupled block, maintain the exact frozen-exterior Wilson sampler of WARD_NATIVE_COUPLED_STAR_HEATBATH, whose one-pivot Wilson acceptance has a uniform positive lower bound. The full marked rejection-and-hold transition at exterior \(e\) is \((1-\epsilon(e))I+\epsilon(e)\Pi_e\), exact \(\Pi_e\) Gibbs for the original positive reference \(A\), with \(\epsilon(e)\ge c(1+\beta)^{-D}\) on nonzero-mass exteriors. For any random-scan selection independent of field, the original-reference Dirichlet form of the hold chain is at least \(c(1+\beta)^{-D_{\max}}\) times the exact block Gibbs chain's form: for each block condition on its true exterior and multiply \(\operatorname{Var}_{\Pi_e}(f)\) by \(\epsilon(e)\). This is an overhead bound for the same physical reference, not a bound on the exact block Gibbs chain's own spectral gap or on unrestricted heavy endpoint signs. Interpolation arithmetic and physical cofactor evaluation costs remain separate.

The companion checker passes 16,646 exact assertions. It exercises the translated half-ball cube construction, inverse polynomial coefficient transport, Haar averaging on transitive finite models, and conditional marked Dirichlet form comparison. These are finite algebra checks of identities used by the proof, not numerical samples of the physical \(N=36\) ensemble.
