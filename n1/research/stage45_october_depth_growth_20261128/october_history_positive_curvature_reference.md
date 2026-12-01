# A depth-uniform positive compact curvature reference

Use the actual identity linearized October gauge precision \(H_j\) from [PR 201][linear] and its exact flat-holonomy extension in [the covariant mean note](october_history_flat_and_covariant_mean.md). With the same bounded positive coefficient assumptions as those notes, there are compact, gauge-invariant, nonnegative reference actions \({\cal R}_j(V)\), with constants independent of \(j\) and volume, such that
\[
 c \sum_p\operatorname{price}(V_p)
       \le {\cal R}_j(V)
       \le C\sum_p\operatorname{price}(V_p)
                \quad\text{on the entire real compact domain.}    \tag{1}
\]
Their exact quadratic classical form at **every** flat \(V\) is \(H_j^V\), with the original joint gauge history's holonomies and endpoint convention. They have uniform exponential analytic coefficient bounds on a fixed small intrinsic-curvature chart. This is a positive nonlinear reference construction, not an identification with the actual integrated scalar.

## Positive plane multipliers of the exact quadratic form

Use \(d(p)=(e^{ip_\mu}-1)_\mu\) and the fictitious full diagonal covariance \(D_\mu(p)\) of [PR 201][linear]. For \(p\ne0\) real, the exact weighted exterior-square identity gives
\[
 \langle a,H_j(p)a\rangle
   =\sum_{\mu<\nu}\kappa_{j,\mu\nu}(p)
                         |d_\mu(p)a_\nu-d_\nu(p)a_\mu|^2,
 \qquad
 \kappa_{j,\mu\nu}=
   \frac{D_\mu^{-1}D_\nu^{-1}}
        {\sum_\lambda D_\lambda^{-1}d_\lambda(p)d_\lambda(-p)}.
                                                                  \tag{2}
\]
Indeed this is the expansion of the weighted squared norm minus its squared projection onto the weighted gradient, with the gradient norm as denominator. The bounds \(c/\widehat p^2\le D_\mu(p)\le C/\widehat p^2\) imply fixed positive upper and lower bounds for each plane multiplier \(\kappa\). At the small complex momenta of that proof, \(D_\mu^{-1}=s_L/A_\mu\) and the denominator in (2) is \(s_L^2 C_*\). Thus the apparent pole cancels as
\(\kappa_{j,\mu\nu}=1/(A_\mu A_\nu C_*)\).
Away from zero the same complex strip bounds on \(D_\mu\) and its gradient contraction apply. Therefore \(\kappa\) is holomorphic and bounded on a fixed complex strip, with a common positive lower bound on its real restriction including \(p=0\). At \(j=0\) take the bare constant \(c_{\rm W}\). The multipliers are real and even on real momenta by the diagonal covariance formula; their Fourier coefficients are real and even. After reducing the strip width by a fixed amount, the principal square root \(\sqrt{\kappa_{j,\mu\nu}}\) is holomorphic and bounded there, since the values stay near the positive real spectral interval by Cauchy bounds. Its Fourier coefficients \(w_{j,\mu\nu}\) have uniform exponentially weighted absolute sums.

## Compact covariant square action

On the cover use fixed boundedly efficient coordinate paths between any two plaquette basepoints, of length \(O(1+d(x,y))\). For a face component \(f_\alpha(y)\), where \(\alpha=\mu,\nu\) fixes one oriented plane, use the actual covariant kernel
\[
 ({\cal W}_j^V f)_\alpha(x)=
        \sum_y w_{j,\alpha}(y-x)\operatorname{Ad}(P_{x,y}(V))
                               f_\alpha(y).
\]
Keep every winding copy \(y\) when evaluating on a finite periodic field. The kernel acts in the common basepoint color algebra and is uniformly bounded in both absolute row and column sums. This follows from the exponential summability and unitary transports, regardless of the compact \(V\). For a fixed smooth conjugation-covariant clipped logarithm \(F_{\rm c}(U)\), equal to \(\log U\) near identity and zero before its cut, put \((F_{\rm c}(V))_p=F_{\rm c}(V_p)\). Define
\[
 {\cal R}_j(V)=\|{\cal W}_j^V F_{\rm c}(V)\|_2^2
                    +A\sum_p\operatorname{price}(V_p)^2 .
                                                                  \tag{3}
\]
Both terms are exact real compact quantities, nonnegative and gauge invariant. The norm squares at flat \(V\) have the analytic continuation given by their bilinear real inner product, on a common small Pauli chart. In the parallel cover frame at flat \(V\), all path transports reduce to identity on twisted arrays, so the first kernel is the exact twisted periodization of its multiplier \(\sqrt{\kappa}\). There \(F_{\rm c}=0\) and its differential is the covariant curl. Thus the first term in (3) has quadratic Taylor coefficient exactly (2) with the actual twisted \(H_j^V\). The second term starts in quartic degree at every flat \(V\).

For the upper estimate in (1), \(\|F_{\rm c}(U)\|^2\le C\operatorname{price}(U)\) globally on the compact group, by the local quadratic price at identity and the clipped bound off that chart. Also \(\operatorname{price}(U)\le2\). Schur's inequality for the kernel then gives the upper estimate uniformly.

## Lower estimate including all compact rough fields

Work first on the infinite cover, with a finitely supported real \(f\). The identity operator \({\cal W}_j^I\) has a fixed positive lower singular value \(\gamma\), by its plane Fourier multipliers. Truncate its kernel and the covariantized kernel at radius \(R\) with uniform operator error below \(\gamma/8\); the same finite \(R\) works for every \(j\) and \(V\) because of the exponential row and column bounds. Choose a fixed large length \(\ell\) and a locally finite real cutoff partition \(\{\chi_z\}\) supported on boxes of radius \(O(\ell)\), with bounded overlap and \(\sum_z\chi_z^2=1\). Choose translates of a fixed smooth bump normalized by the sum of their squares, so that
\(\sum_z|\chi_z(x)-\chi_z(y)|^2\le C\min\{1,d(x,y)^2/\ell^2\}\).
The vector-valued commutator obeys
\[
 \Big(\sum_z\|[{\cal W}_j^V,\chi_z]f\|^2\Big)^{1/2}
                         \le C\ell^{-1}\|f\|.
\]
To see this, at each output site apply the triangle inequality in the cutoff index and then Schur to the scalar absolute kernel multiplied by \(C\,d(x,y)/\ell\). Its moments are uniformly finite. The same proof applies to the truncation. Choose \(\ell\) so that this commutator is smaller than any fixed prescribed fraction of \(\gamma\|f\|\).

A patch is good if every fundamental plaquette in its enlarged comparison box has price at most a fixed small \(\tau\). Enlarge by enough of \(R+\ell\) to contain all retained paths of the truncated operator hitting its support. On that box a rooted coordinate frame makes every link close to identity by \(C(\ell+R)^2\sqrt{\tau}\), using the usual bounded word filling on the cover. Products along the truncated paths then differ from identity by at most another fixed coefficient times \(\sqrt{\tau}\). Frame rotations are norm preserving. Thus on \(f_z=\chi_z f\), the truncated actual kernel differs from the truncated flat kernel in operator norm by at most \(C_{\ell,R}\sqrt{\tau}\) from the fixed finite path range and uniform absolute rows. Choosing \(\tau\) sufficiently small, and including the two truncation tails, gives
\(\|{\cal W}_j^V f_z\|\ge(\gamma/2)\|f_z\|\)
on every good box.

Let \(B\) be the set of plaquettes of price greater than \(\tau\). For \(f\) bounded uniformly, the sum of \(\|f_z\|^2\) over bad boxes is bounded by \(C_{\ell,R}\|f\|_\infty^2\) times the number of such plaquettes in the fixed enlarged neighborhood of the support of \(f\). Each rough plaquette is counted at most finitely many times at fixed \(\ell,R\). On good boxes, use the preceding lower bound. The exact partition and the commutator estimate give
\[
 \sum_z\|{\cal W}_j^V(\chi_z f)\|^2
       \le 2\|{\cal W}_j^V f\|^2+2 C^2\ell^{-2}\|f\|^2.
\]
With \(\ell\) large as already chosen, it follows that
\[
 \|{\cal W}_j^V f\|^2\ge c_1\|f\|^2
                 -C_1\|f\|_\infty^2\,\# B
\]
on the relevant finite support and its fixed enlarged neighborhood.

For a finite periodic \(V\), use its exact periodic cover pullback. Apply the last inequality to \(F_{\rm c}(V)\) in an expanding rectangle of copies of one period and zero outside. Divide by the number of copies and take the limit. The periodized output is its exact finite-volume value since the kernel is summable, and boundary errors divided by the rectangle volume vanish. The finite-support rough counts divide to the actual torus \(\#B\), and the boundedness of \(F_{\rm c}\) is uniform. This also handles small periods where a comparison box may wind. Consequently \(\|{\cal W}_j^V F_{\rm c}(V)\|^2\ge c_2\sum_{p\notin B}\operatorname{price}(V_p)-C_2\#B\) on the finite torus, since the chosen clipping equals the principal logarithm at \(\tau\). The additional term in (3) costs at least \(A\tau^2\) per \(p\in B\), so fixed sufficiently large \(A\) both pays the loss \(C_2\#B\) and dominates \(c_2\sum_{p\in B}\operatorname{price}(V_p)\). This proves (1).

## Analytic coefficient locality

On a fixed small intrinsic-curvature rectangle \(F_{\rm c}=\log\) and each logarithmic face admits a complete absolute coefficient bound \(C(\delta+s)\) at coarse Pauli radius \(s\). Each path costs at most \(e^{Cs\,\operatorname{length}}\) in that norm, by the exponential and inverse transport series. Choose \(s\) and the exponential connected support weight small compared with the decay of \(w_{j,\alpha}\). The rooted coefficient sum of (3) is then bounded by \(C(\delta+s)^2\) uniformly, exactly as for the covariant mean. For the square term its two paths and faces share the anchor \(x\), and the product of their coefficients retains all analytic degrees. For the local price-squared term the coefficient bound is \(O((\delta+s)^4)\), since \(\operatorname{tr}\log V_p=0\) on the common chart and the first price variation in the plaquette logarithm vanishes. Path roots and periodic winding multiplicities are charged on the cover before quotienting.

The construction is defined on the complete compact real field space and yields an admissible positive reference quadratic through arbitrary flat holonomies. A full output-to-input estimate still requires controlling the exact opposite compensation of (3) against the actual nonlinear effective gauge activity, its stationary relative lower bound, and the independent fermion and physical source parameters.

[linear]: https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/201
