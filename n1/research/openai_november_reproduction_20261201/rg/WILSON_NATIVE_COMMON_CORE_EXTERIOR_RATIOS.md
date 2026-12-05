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

