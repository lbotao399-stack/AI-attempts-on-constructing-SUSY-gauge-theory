# Same-history common-core comparison for native Wilson exterior partition ratios

Route: complete native Wilson–Majorana Ward matrix of PR #268, at one fixed mass; heavy \(m=-1/2\) and any declared light mass are separate applications. No positivity, global gap, or transfer from overlap is assumed. Keep the actual AP seam, fixed Berezin orientation, Wilson plaquette action, exact owned/correlated Haar variables, original row weights, and all physical source contacts. Input scope: WARD_NATIVE_ABSOLUTE_MOMENT_ENCLOSURE.md, WARD_NATIVE_COUPLED_PAIR_QUADRATIC.md, and previous flowed-chart obstruction c6eeb14. This supplies a nonextensive comparison with a precisely specified genuine remaining normalization margin.

## 1. The two exteriors have a shared core, not independent histories

Pair the two exterior completions over **the same** free Haar draw \(x\), with actual maps \(U_i(x)\). E.g., for a fixed ordered coarse product one solves the last link in both completions using the same other two links; their common Haar density is exact. Count all changed fine links, including those solved links, in a set \(S\). The assertion below requires \(S\) bounded in the desired local comparison; a nonlocal flow is not assumed to have this property.

Let \(R\) contain the full spin-color coordinates of the sites incident to \(S\); its dimension \(s\) is even and at most \(24|S|\). The Wilson matrix is nearest neighbor, with a diagonal mass independent of links at the fixed mass in scope. Its same principal complement \(K(x)\) outside \(R\) appears literally in both \(C D_W(U_i(x))\), in the same basis and orientation. There is no assumption that \(K\) is gapped, Pfaffian positive, or independent of \(x\).

Every elementary physical source-coefficient term is a Pfaffian of a genuine *bordered* skew matrix times its scalar rooted coefficient. A linear pair insertion is a pair of appended rows; a skew bilinear insertion expands exactly in ordered rank-two wedge pairs; all multi-marks include their complete partition terms, with every mixed mass/gauge/clover contact kept before doing this expansion. This is the original finite Berezin polynomial equality, also at physical zeros. The complete spatial sum or clover projection may be left as an explicit sum of elementary terms. It is not replaced by a local term. A spectator scalar/Pfaffian term has zero border. An original source row can be dense: it adds one border row, not its support size to the rim. Coefficient and derivative norm prices must be charged for the **complete** sum at its native normalization.

After reordering the same core first, an elementary term has
\[
 {\cal B}_{i,j}(x)=\begin{pmatrix}K(x)&T_{i,j}(x)\\-T_{i,j}(x)^T&C_{i,j}(x)\end{pmatrix},
 \qquad d_j=s+b_j ,
\]
where \(b_j\) is the even number of additional source coordinates in that term. Any permutation and Berezin signs apply to both exact terms and are retained. A scalar trace source, multiple Ward rows or constant contacts can be added to the same envelope without changing the argument.

## 2. Sharp trimmed core envelope, with no global inverse or regularization

For even \(d\) define
\[
 J_d(K)=\prod_{\ell=1}^{\max(0,(n_K-d)/2)}\sigma_\ell^{\mathrm{pair}}(K),
\]
where the paired singular values decrease and \(n_K=\dim K\). If \(n_K<d\), the empty product is one (then the entire matrix is already local-size). Multiplicities of singular values are even for a complex skew matrix by unitary skew-Takagi form; in the real native case they are the ordinary skew singular pairs. This definition uses the actual common core, including its small spectrum. In contrast to whole-volume spectral clipping, it removes at most \(d/2\) pairs.

Embed \(K\) with zeros on the \(d\)-dimensional rim. Its difference from \({\cal B}\) has rank at most \(2d\), so the singular-value rank interlacing inequality gives \(\sigma_{k+2d}({\cal B})\le\sigma_k(K)\) whenever \(k\le n_K-d\). The first \(2d\) singular values are bounded by \(L\ge\max(1,\|{\cal B}\|,\|K\|)\); because \(|\operatorname{Pf}{\cal B}|^2=|\det{\cal B}|\),
\[
 \boxed{|\operatorname{Pf}{\cal B}|\le L^d J_d(K).}
\]
When \(n_K<d\), the bound follows directly from the norm. When the common-core nullity exceeds \(d\), this full bordered coefficient is exactly zero; if many core singular pairs are small, all but the omitted \(d/2\) continue to suppress the actual full coefficient. This does not infer suppression based on the source-free physical Pfaffian. The deterministic bound is sharp: take a diagonal skew core whose smallest \(d\) coordinates are null and couple all \(d\) one-to-one to the rim with coupling \(L\); each new pair has singular value \(L\), and the Pfaffian has magnitude \(L^d J_d(K)\). The same result is valid if there is no rank defect at all; the exact formula never divides by a potentially zero core.

## 3. Direct difference estimate retaining signed source cancellations

At fixed shared \(x\), use the line of matrices \({\cal B}_{t,j}=(1-t){\cal B}_{0,j}+t{\cal B}_{1,j}\); it is a differentiating path of finite polynomials, **not** an assumed path inside an admissible gauge space. Both endpoints share \(K\), so their difference has rank \(\le2d_j\). Expand the skew difference by unitary skew-Takagi into at most \(d_j\) wedges with coefficients of modulus \(\le\epsilon_j:=\|{\cal B}_{1,j}-{\cal B}_{0,j}\|\), and both wedge rows unit norm. Differentiating the Pfaffian in each wedge direction equals (up to the fixed orientation sign) the Pfaffian with that two-row border appended. This is Euler’s finite exterior-algebra identity, including at a zero Pfaffian. Thus the exact comparison uses the \(d_j+2\) rim envelope, not an inverse \(D_W^{-1}\).

Choose one common even \(d_\star\ge\max_j(d_j+2)\), and a common \(L\ge1\) bounding both endpoint bordered norms plus one so that it bounds the comparisons with these unit extra wedges (the extra off-diagonal block has norm one). Then \(J_d(K)\le L^{(d_\star-d)/2}J_{d_\star}(K)\) for \(d\le d_\star\), including empty products. For each term with rooted scalar \(c_{i,j}\),
\[
 |c_{1,j}\mathrm{Pf}{\cal B}_{1,j}-c_{0,j}\mathrm{Pf}{\cal B}_{0,j}|
 \le J_{d_\star}(K)
 \left[
  |c_{1,j}-c_{0,j}|L^{(d_j+d_\star)/2}
 +|c_{0,j}|\,d_j\epsilon_j L^{(d_j+2+d_\star)/2}
 \right].
\]
The operator norm \(\epsilon_j\) here includes the exact change in every actual source row and contact border, not only the sea. For a single link in the Wilson sea block the norm cost is at most its adjoint chord; for a collection sum those chords and the actual rooted mark differences. One can instead reverse the role of endpoints in the scalar factors and take the smaller enclosure. For an exact row \(Y_{i,a}=\lambda_a F_{i,a}\) sum the bracket over *all* its elementary terms with unchanged \(\lambda_a\); summing over required rows yields a finite \(\mathcal B(x)\) for the weighted vector difference. Rooted gauge-dependent coefficient geometric bounds may be supplied before doing this sum; uniform row-count or continuum-scale bounds are not inferred from the per-term estimate.

## 4. Nonextensive normalized Ward comparison

Let \(w_i(x)\) be the full native Wilson exponent under the same Haar frame at the two exteriors, without normalizing it prematurely. The separate gauge inequality
\[
 e^{-q(x)}\le w_1/w_0\le e^{q(x)},\qquad
 q(x)=6\beta\sum_{e\in S}\|U_1(x)_e-U_0(x)_e\|
\]
follows by telescoping plaquette products and the six incidences per fine link; it includes the changed external Wilson factors. The actual marked absolute law is \(A_i(x)=\sum_a|Y_{i,a}(x)|,\ Z_i=\int w_i A_i\,dx\), and the complete signed row vector numerator is \(I_i=\int w_i Y_i\,dx\). Their differences are bounded by the *same native* error
\[
 {\cal D}=\int w_0(e^q-1)A_0\,dx+
           \int w_0 e^q\, J_{d_\star}(K)\,\mathcal B\,dx ,
\]
namely \(|Z_1-Z_0|\le{\cal D},\ \|I_1-I_0\|_1\le{\cal D}\). Consequently, for \(Z_0,Z_1>0\),
\[
 \left|Z_1/Z_0-1\right|\le{\cal D}/Z_0,\quad
 \|\nu_1-\nu_0\|_{\rm TV}\le{\cal D}/Z_0,\quad
 \|I_1/Z_1-I_0/Z_0\|_1\le2{\cal D}/Z_0 .
\]
The constants use \(\|I_i\|_1\le Z_i\); the absolute density variation itself is bounded by the same integral. In particular a same-history comparison after restriction to any common measurable core event is proved with the same positive core and no large fine-field chart. If one conditions on a core spectral region, there is **one** shared event and normalization in these formulas, not separately normalized histories with incompatible cuts. For a physical signed vacuum denominator \(D_i=\int w_i \mathrm{Pf}(CD_W)\), add its independent unmarked bound with the same proof, and verify a nonzero signed margin; do not replace \(D_i\) by \(Z_i\). For the native quadratic Ward \(P,\widehat\delta\), apply the normalized row error to products of independently integrated means and unchanged contraction matrices, not to an expectation of a within-history product. One can then bound a ratio only if the actual determinant channel margin beats this comparison.

This reduction does not demand that an absolute fine-link perturbative chart be typical. It permits an extensive and fully realistic common background, exact core zeros, and signed exterior/source cancellations. The decisive remaining native supplier is the ratio \(Z_0/\int w_0 J_{d_\star}(K)\) at the physical marked scale (and any required signed determinant margin). It is **not** supplied by singular-value interlacing: a small local skew pair can make the full marked denominator arbitrarily small even if the shared core stays invertible. In particular a large unnormalized trimmed-core expectation cannot be treated as a positive lower bound on the original physical Ward signal. Evaluation of this ratio requires actual physical exterior/source data; no score increase follows here.

## 5. Actual-ball normalization removes the trimmed-core margin on typical released exteriors

There is a separate, stronger relative comparison when the true exterior variation can be placed into a finite set of genuine released Haar coordinates. Write \(y\in \Omega=SU(2)^q\) for those coordinates and \(x\) for the same remaining Haar draw; freeze all other variables. This is valid for the exact ordered-product fibers using their free coordinates and solved last links when the \(y\)-moves change only a bounded collection of finite words. It is not assumed for an arbitrary nonlinear gauge-flow parametrization. At each \(x\), all original unnormalized Pf/source rows \(Y_a(y,x)\) are polynomials in the quaternion entries of this finite collar, of degree at most \(D\) separately in each coordinate, with constants independent of total volume at fixed local collar/mark order. To see finiteness, every changed entry of the Wilson matrix shares one of the finitely many incident full site spin-color coordinates, while a source insertion only adds its actual border coordinates and finite path factors. In a Pf matching each such coordinate occurs at most once; the remaining (possibly extensive) common core does not use \(y\). The source term count or its coefficient size need not be bounded for this argument, since the **actual summed row** is one polynomial of bounded degree if all its terms share the same bound. No absolute values are expanded as polynomials.

For a product of radius-\(r\) geodesic balls on \(\Omega\), center it at \(y\) and write each link as \(y_j q(v_j)\) in stereographic coordinates \(q(v)=(1-|v|^2,2v)/(1+|v|^2)\). Here \(|v_j|\le \tan(r/2)\). Clear the denominator \(\prod_j(1+|v_j|^2)^D\) and rescale the coordinates to unit balls. This produces an ordinary polynomial of degree at most \(2D\) per coordinate triple, with fixed volume-independent dimension. Its value and rescaled derivative norms are uniformly bounded by its \(L^1\) norm on the product of unit balls: for instance use the invertible finite monomial Gram matrix \(G_{\alpha\gamma}=\int z^{\alpha+\gamma}\,dz\) to recover each coefficient from moments of the polynomial. The resulting constant depends only on \(D,q\). For \(r\le1\), the denominator, its rescaled derivatives, and the normalized Haar-versus-Euclidean densities are uniformly bounded above and away from zero. Returning to geometric coordinates, for \(y'\) inside that same product ball, \(h=\sum_j\mathrm{dist}(y_j',y_j)\), gives the explicit kind of bound
\[
 \|Y(y',x)-Y(y,x)\|_1\le C_{q,D}\frac{h}{r}
      \operatorname{Av}_{B(y,r)} A(\tilde y,x).
\]
The comparison is simultaneous for all \(y'\) in the ball, including choices depending on the full exterior. A value bound with \(C_{q,D}\) also applies at \(y\) itself. Haar averages here have no unspecified relative density or denominator; signs and full cofactor sums are inside the actual \(A\).

At fixed \(x\), if changing collar coordinates by distance \(h\) changes the relevant word links by total fundamental chord at most \(L_{\rm word}h\), then the Wilson log density varies by at most \(6\beta L_{\rm word}h\). Finite ordered solutions satisfy this by exact product telescoping; no factor involving all remote links is paid. Take
\[
 r\le (1+6\beta q L_{\rm word})^{-1}.
\]
Wilson weights anywhere in the product ball are comparable to the center by \(e^{\pm1}\). With actual \(Z(y)=\int w(y,x)A(y,x)\,dx\) and \(\bar Z_r(y)=\operatorname{Av}_{B(y,r)}Z\), the same elementary density argument as in Section 4 now gives
\[
 |Z(y')-Z(y)|,\quad
 \|I(y')-I(y)\|_1,\quad
 \int |w(y',x)A(y',x)-w(y,x)A(y,x)|\,dx
 \ \le\ C_{q,D}\frac{h}{r}\,\bar Z_r(y).
\]
For the signed numerator bound apply the pointwise inequality to the actual full rows using their Wilson factors. In the direct Wilson difference term one may use either \(Z(y)\le C_{q,D}\bar Z_r(y)\) from the value estimate, or keep that term separate.

The crucial **physical** typical normalization is automatic once these Haar coordinates are genuinely exposed. Let \(\mu(dy)=Z(y)\,d\sigma(y)/\int Z\,d\sigma\), i.e. the actual \(A\)-tilted marginal at the frozen exterior. Product-ball Haar averaging is stationary and symmetric. Tonelli gives
\[
 E_\mu\!\left[\frac{\bar Z_r(Y)}{Z(Y)}\,1_{Z(Y)>0}\right]
 =\frac{\int_{\{Z>0\}}\bar Z_r(y)\,d\sigma(y)}{\int Z\,d\sigma}\le1 .
\]
Consequently for any \(0<\kappa<1\), outside an exterior set of **actual** probability at most \(\kappa\), the relative partition error and conditional total variation for every such nearby \(y'\) are bounded by \(C_{q,D}h/(r\kappa)\), with twice this constant for normalized signed rows. Positivity of \(Z(y')\) follows whenever this error is \(<1\). More strongly, for any measurable selected collar move satisfying \(h\le h_0\) in the product ball, the actual averaged total-variation cost is at most \(C_{q,D}h_0/r\) (using the trivial cap \(1\) for conditional comparison, classifying a zero endpoint as maximal bad cost). This is proved by the same expectation above, not by an \(L^\infty\) lower bound or by applying a pure-Wilson comparison to a Pfaffian-sign event. For the difference of bounded normalized quadratic Ward forms \(q_B\), use \(|q_B(\mu')-q_B(\mu)|\le2\|B\|_{\max}\|\mu'-\mu\|_1\), since both normalized absolute-row means have \(\ell^1\) norm at most one. Any sign claim still needs the observed native determinant margin.

This actual-ball bound removes the unknown trimmed-core normalization for a typical small-move collar interface in the true absolute Ward law. It preserves all source strata, needs no inverse of either full or core sea, and all constants depend on collar and degree, not microscopic volume. What remains for the campaign is to show the **chosen flowed/history construction** always exposes such genuine local Haar variables and produces small enough collar moves \(h\) in this native metric, or else to bound the residual bad interfaces in the actual pushforward. If the comparison has many shells, root/scale summability is not free. The result does not recover a nonzero signed vacuum ratio or certify the target \(P,\widehat\delta\) at \(\beta_N=4\log N\). No score claim.

## 6. Physical one-link concentration and an averaged \(O(\sqrt\beta)\) exterior slope

On an actual private one-link Haar coordinate, freeze all other actual fine links at any allowed exterior. No smooth hard cutoff is present in the native Wilson route. At this fixed exterior the exact local Wilson weight is a constant times \(W_a(q)=\exp(aq\cdot q_*)\), where \(q_*\) is the actual staple maximizer and \(a=\beta|h|\in[0,6\beta]\); choose any \(q_*\) at \(a=0\). Let \(u=|q-q_*|\), \(r=(1+a)^{-1/2}\), \(A(q)=\sum_j|Y_j(q)|\) with each actual full marked Pfaffian polynomial of degree \(\le D\) in this quaternion. Fibers where every relevant row is identically zero have zero \(A\)-weight and need no normalized assignment.

The same stereographic coefficient estimate at the maximizer gives the following pointwise bound, even if \(A(q_*)=0\) to its maximal order:
\[
 \|Y(q)\|_1+r\|\nabla_{S^3}Y(q)\|_{1,\mathrm{op}}
 \le C_D(1+u/r)^{2D}\operatorname{Av}_{B_{\rm chord}(q_*,r)} A .
\]
To see the global value bound, the numerator polynomial has degree at most \(2D\) in \(v=\tan(\theta/2)\omega\) and coefficients after rescaling the small ball bounded by the stated mean. The factor \((1+|v|^2)^{-D}\) exactly controls its growth near the opposite pole: \((1+|v|/r)/\sqrt{1+|v|^2}\le1+u/(2r)\). On the hemisphere \(|v|\le1\), differentiation of the finite polynomial and the reciprocal denominator gives the same normalized estimate with a factor \(r^{-1}\) and fixed constants. On the far hemisphere \(u\ge\sqrt2\), each great-circle restriction of each raw polynomial is trigonometric of order at most \(D\); a Fourier coefficient derivative bound gives \(\|\nabla Y_j\|_\infty\le C_D\|Y_j\|_\infty\). The global value bound and \(u\ge\sqrt2\) then give the desired derivative bound there as well. Apply the argument row by row and sum (no derivative of \(|Y_j|\) at a zero is required).

On the small chord ball, \(e^{a(q\cdot q_*-1)}\ge e^{-1/2}\) and the normalized Haar volume is at least \(r^3/(3\pi)\). Outside the ball use the exact Haar shell formula \((2/\pi)u^2\sqrt{1-u^2/4}\,du\), \(W_a(q)/e^a=e^{-a u^2/2}\), and the preceding polynomial growth bound. After \(t=u/r\), both sides have the same \(r^3\) factor. For \(a\ge1\), \(ar^2\ge1/2\); for \(a<1\), the support in \(t\) is bounded by \(2\sqrt2\) and the same bound absorbs a factor \(e^2\). The actual *source-weighted* conditional tail is therefore
\[
 \frac{\int_{u>Rr} W_a(q)A(q)\,dq}{\int W_a(q)A(q)\,dq}
 \le C_D\int_R^\infty(1+t)^{2D}t^2 e^{-t^2/4}\,dt .
\]
This is uniform in the exterior and in all signed polynomial coefficients. In particular there is no \(m\)-near-zero loss, no assumed nonzero reference current, no extensive normalizer, and no gap assumption. Distinct private events whose selected links touch no other selected event and whose Wilson staples depend only on frozen variables can be controlled by sequential conditioning using these same conditional constants, despite the nonproduct Pfaffian law. This lower bound uses the **local average of the actual mark**, not a guessed positive value at a staple. It is distinct from an almost-sure statement about all exterior-patch geometries.

The same derivative estimate and the exact inequality \(|\nabla W_a|\le au W_a\) give
\[
 \int \|\nabla(W_a Y)(q)\|_{1,\mathrm{op}}\,dq
 \ \le\ C_D r^{-1}\int W_a(q) A(q)\,dq .
\]
Indeed the integrated row-derivative part has identical \(r^3\) cancellation; the Wilson derivative pays \(a E[u]\le C_D ar\le C_D/r\) by the tail. The analogous absolute-density variation follows from \(\big|\sum|b_j|-\sum|c_j|\big|\le\sum|b_j-c_j|\) along paths, without choosing signs at row zeros.

For the true normalized released exterior, a fixed left or right translation of one such held Haar coordinate by distance \(h\) now has **averaged** joint density variation divided by the actual native absolute normalization \(\le C_D\sqrt{1+6\beta}\,h\). Integrate the path derivative above, change variables by Haar invariance at each interpolation time, and then integrate the same unmodified remaining fine variables. It follows that under the actual tilted exterior law the mean conditional total-variation cost and the mean normalized complete signed-row drift satisfy the same bound up to a factor two. For a sequence of independent-coordinate translations simply telescope, comparing Haar shifts of the same full polynomial once per coordinate. More generally a genuine local diffeomorphism path with bounded inverse Haar Jacobian \(J\) and coordinate speed \(h\) incurs the stated cost multiplied by \(J\). This latter estimate is conditional on its measured Jacobian; no arbitrary flow is declared Haar preserving. These averaged bounds do not require an \(O(\beta^{-1})\) local collar radius or a pointwise conditioned partition margin.

The supplier exposed by this calculation is now concrete: it remains to realize the proposed flowed observation as local genuine private tests (or finite-word coordinate moves with Jacobian control), with \(\sqrt\beta h\) sufficiently small and a summable rooted law on the actual sequence. The missing sign of the Ward reader, ordinary signed vacuum ratios, and any rare unpaired/nonlocal flow interfaces remain separate.

### Application to the actual ordered three-link fibers

For a move of a retained coarse link \(y=U_{\rm coarse}\) at fixed free Haar coordinates, the only changed fine edge is \(U_3=(U_1U_2)^{-1}y\). This is an orthogonal quaternion map, so the actual conditional exponent in \(y\) is still a single true staple tilt with \(a\le6\beta\). This identifies a directly available coarse-exterior interface under the actual retained measure, without postulating a flow parametrization. Conversely if one of the two free links moves at fixed retained product and fixed other free link, exactly that link and the solved link vary, each by an orthogonal quaternion map. These varying fine links are collinear in the same orientation at distinct axial positions, so they cannot occur together in an elementary plaquette (the two links of a given orientation in a plaquette are displaced *transversely*). The exact exponent is hence linear in the free quaternion with a combined staple stiffness \(a\le12\beta\). All concentration and averaged \(O(\sqrt{1+12\beta})\) statements apply. The local degree bound is still finite because the Wilson rim contains at most four endpoints and each direct source exponent is a fixed finite clover/path word. Conditioning on either released free coordinate says nothing about their joint independence; the physical coupling is retained.

