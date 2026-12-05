# Exact native spectral-leaf elimination for a coupled three-link Wilson path

## Physical block, not an independent fifth link

On the original heavy \(N=36\) same-bond geometry keep marked clover links at clocks \(0,11\). Instead of the independent clock-3 fifth link, allow three successive spectators at clocks \(4,5,6\). Exactly two of their temporal plaquettes contain two active links; the Wilson graph on the spectators is the genuine chain \(4\!-\!5\!-\!6\), not the earlier two-link block times an independent one-link measure. For this straight-bond fixture all other plaquette links are the identity. Endpoints each have five ordinary identity staples, the middle link has four, and the two shared terms are both positive quaternion dot products. The added clock \(4\) is at distance at most seven from every other active clock, and electric clover offsets affect the separation by at most two; it never participates directly in a pair at lags \(11,12,13\). The same checks hold for spectators at \(5,6\). The only original direct marked links are still \(0,11\), though all three spectator links act in the physical AP propagator and sea.

More generally fix any genuine exterior with a two-edge Wilson path, exactly one shared plaquette per edge and no plaquette containing all three active links. In quaternion coordinates the full local pure-Wilson conditional exponent, up to an exterior constant, is
\[
 h_-\cdot x+h_0\cdot y+h_+\cdot z+
 J_-x^TO_-y+J_+z^TO_+y,\qquad O_\pm\in O(4).
\]
Products, cyclic reorderings and inversions of fixed unit quaternions produce exactly these orthogonal maps. Ordinary staples are actual sums \(h_i\), not replaced by aligned values. The same change of variables, if used to flatten an edge \(O_\pm\), acts on every raw source tensor as well. No assumption on relative staple directions is needed. This is a tree identity, not an assertion that arbitrary Wilson plaquette loops have independent leaves.

Let \(F\) be the actual **undivided** native row vector, including full Pfaffian and all original separated source contacts, at fixed exterior. For the same-bond reduced AP chart the raw rows are of degree at most four separately in the three unmarked spectator quaternions: rank-one spin columns times the color differences \(R(q)-I\), and first/second nonzero minors both quadratic, one such group for each directed endpoint. The same grouped-minor count applies to the bordered numerator. For a more general exterior/source chart use its verified degree instead; the method below handles any finite degree and does not presume the same local projected-spin chart for generic geometry.

## Exact local transfer through a genuinely tilted leaf

Write \(Z(t)=\int_{S^3}e^{\sqrt t\,q_0}d\sigma(q)=\sum_{n\ge0}t^n/(4^n n!(n+1)!)\) for normalized Haar. At fixed \(y\), the true two leaf fields are \(a_\pm=h_\pm+J_\pm O_\pm y\) and \(t_\pm=|a_\pm|^2=c_\pm+d_\pm\cdot y\). The leaves are conditionally independent **only given this actual middle link and the fixed exterior**. For an ordered coordinate set \(I=(i_1,\ldots,i_d)\) define its unnormalized leaf moment
\[
 {\cal L}_I(a)=\int q_{i_1}\cdots q_{i_d} e^{a\cdot q}d\sigma
 =\sum_{\mathcal P}2^{d-|\mathcal P|} Z^{(d-|\mathcal P|)}(|a|^2)
       \prod_{\{r,s\}\in\mathcal P}\delta_{i_r i_s}
       \prod_{u\notin\cup\mathcal P}a_{i_u}.
\]
Here \(\mathcal P\) runs over disjoint pairs of **labeled positions**, including the empty pairing. Differentiate \(Z(|a|^2)\) in the coordinates: a derivative on \(Z^{(k)}\) creates a new singleton with factor \(2a_i\), and a derivative acting on a previous singleton pairs it via a Kronecker delta. This inductive formula works at vanishing fields and at arbitrary transported directions. The leaf is removed at the level of raw coefficients, not by dividing through a possibly zero Pfaffian.

For a raw spectator polynomial \(F(x,y,z)\), expand only its leaf coordinates and apply these two moment maps. The exact unnormalized native numerator is
\[
 {\cal E}F=\int_{S^3}e^{h_0\cdot y}
   \sum_{k,l} Q_{kl}(y)\, Z^{(k)}(t_-(y))Z^{(l)}(t_+(y))\,d\sigma(y).
\]
The coefficient polynomials \(Q_{kl}\) are linear contractions of the *original* cofactor coefficients with the tensor rule above. For degrees \(\le4\) at each spectator there are at most 25 radial-derivative pairs and \(\deg Q_{kl}\le12\). A center-even leaf polynomial has only source degrees \(0,2,4\); the singleton degree increments at radial indices \(k=0,\ldots,4\) are bounded by \(0,0,2,2,4\), respectively. Unlike the original whole raw row, the conditional leaf-contracted \(Q_{kl}\) need not be center-even in \(y\) if \(h_\pm\ne0\). Do not reuse an even-only center interpolation in that case.

The same rule accelerates an actual added clock-4 border without new axis-dependent 30-dimensional solves. At fixed original spectators factor the 24-dimensional base block and evaluate its 6-dimensional Schur data as in the native fifth-link packet. For the added leaf color matrix \(G(q)=\operatorname{diag}(R(q)-I,R(q)^{-1}-I)\) and original border \(\begin{psmallmatrix}I+XG&r\\ H G&\gamma\end{psmallmatrix}\), replace the former spherical weights by the **unnormalized conditional moments** \({\cal L}_a(\det G_{K,S})\). Every candidate paired color minor has quaternion degree at most four; a generic tilted field does not obey the old 97-term isotropic zero mask. Expand as \(\sum_{K,S}{\cal L}_a(\det G_{K,S})\det\begin{psmallmatrix}X_{S,K}&r_S\\ H_K&\gamma\end{psmallmatrix}\). The determinant below the full AP sea is never inverted, so singular conditional leaf blocks are harmless. The pure-Wilson outer weight is different from the old \(5,6\) block: the center field now has four staples and carries the leaf normalizer \(Z(t_-(y))\). The native old aligned relative-mark cubature is not automatically valid when fixed exterior staple axes have broken its common conjugation symmetry.

The true signed mean under the absolute law is \({\cal E}F/{\cal E}A\) for \(A=\sum_j\lambda_j|F_j|\); the pure-Wilson partition \({\cal E}1\) cancels. In particular the physical middle marginal of the absolute reference has mass proportional to \(e^{h_0\cdot y}Z(t_-(y))Z(t_+(y)) E[A\mid y]\), where the last expectation uses the actual normalized two tilted leaves. The polynomial envelopes for \(A\) and the signed covariance matrix can be evaluated by the *same* exact tensor moment engine, using the degree actually incurred by those enclosures. No conditional average of a same-history quadratic is substituted for products of independent integrated raw rows. Outer exteriors have not been replaced or mixed by this block calculation.

## Certified finite replay and a physical non-product control

For arbitrary fixed staples each radial derivative uses positive coefficients
\[
 Z^{(k)}(t)=\sum_{n\ge0}\frac{t^n}{4^{n+k} n!(n+k+1)!}.
\]
On its true range \(0\le t\le T=(|h|+|J|)^2\), truncate at \(M\) with uniform tail bounded by twice the term \(M+1\) at \(T\) when the following ratio is at most \(1/2\). The bound is applied before expanding signed central coefficients. For a coordinate moment from the tensor rule, multiply the radial tails by the absolute coefficient bound from the finitely many pairings and \(|a_i|\le|h|+|J|\). For products of leaf factors use the two respective tail times full upper norm bounds, then multiply by \(e^{|h_0|}\); one can likewise bound individual signed polynomial terms by their exact absolute coefficient norm. Truncated products are finite center polynomials and are integrated against the **true** tilted middle Haar by the same derivative rule (no multiquaternion quadrature is required for that stage). Plain \(Z\) positivity or a certified upper/lower moment bracket handles normalization separately.

The actual straight-bond fixture uses \(\beta=4\log36\), \(J_\pm=\beta\), \(h_\pm=5\beta e_0\), \(h_0=4\beta e_0\). At middle scalar \(s=y_0\), both leaf arguments are \(t=\beta^2(26+10s)\). The central transverse pair moment is \(E[y_i^2\mid s]=(1-s^2)/3\). With \(E_s\) the unweighted quaternion scalar marginal and \(Z_{\rm ch}=E_s[e^{4\beta s}Z(t)^2]\), exact differentiated leaf factors give
\[
 E_W[x_i y_i]=\frac{2\beta}{3Z_{\rm ch}}E_s[e^{4\beta s}(1-s^2)Z'(t)Z(t)],\quad
 E_W[x_i z_i]=\frac{4\beta^2}{3Z_{\rm ch}}E_s[e^{4\beta s}(1-s^2)Z'(t)^2].
\]
All transverse means are zero by a simultaneous rotation. The radial positive series and tilted Beta moments yield directed bins
\[
\begin{aligned}
36^{-64}Z_{\rm ch}&\in (1.083466872,1.083466873)\,10^{-9},\\
E_W[x_i y_i]&\in (0.001995044296,0.001995044297),\\
E_W[x_i z_i]&\in (0.000328103509,0.000328103510),\\
\operatorname{Corr}_W(x_i,z_i)&\in (0.027856430301,0.027856430302).
\end{aligned}
\]
The last endpoints would have identically zero covariance if treated as unconditionally independent spectators. These are **physical Wilson-only** measure checks and do not assert the sign or variance of any final Pfaffian reader. The orbit measure source degree at clocks 0 and 11 has not changed. The signed result still needs native cofactor contractions for the full chain with actual fields.

The companion algebraic verifier passes 40,384 exact modular comparisons of the general radial derivative map against independent direct normalized \(S^3\) moments, including four orthogonal transport maps and non-aligned staples. The physical verifier checks six explicit outward bins (including both endpoint and middle variances), using orders 225 and 320 with positive analytic tails. No score gate closes.


## Actual AP test of the nonisotropic leaf contraction

The companion actual-native cross runner implements clock 4 in the fifth bond slot, keeping the full 24+6 native source/Pfaffian Schur decomposition. It compares two genuinely off-axis conditional clock-5 fields and noncommuting clock-6 fields, with fixed physical source quaternion pairs at clocks 0 and 11. In each case the true tilted field of clock 4 is \(a_-(y)=\beta(5e_0+y)\), whose three transverse components are nonzero. It constructs the conditional weights of all 361 paired color-minor candidates by normalized \(Z^{(k)}\) derivatives (actual native orientation sign negative on even endpoint, positive on odd). The Schur expression is contracted without assuming those weights have the spherical zero mask.

Independently rotate the exact \(S^3\) tilted law to the field axis by left quaternion multiplication with \(a_-/|a_-|\). The center-even degree-four leaf polynomial remains center even in the rotated quaternion. Conditional transverse directions then use the exact 14-point fourth-degree \(S^2\) cubature, and the folded scalar square uses a directed two-node Gaussian rule, validated at moments 0 through 3 of the original \(\mathrm{Beta}(1/2,3/2)\) tilt by \(\cosh(|a_-|\sqrt{x})\). The normalized 28-node average is therefore exact for the original tilted leaf, not numerical angular sampling. It inserts the actual rotated signs of the quaternion scalar and vector into the \(6\)-dimensional Schur solves. The two routes overlap on all seven actual AP output intervals in both genuine fixed-center examples (14 interval checks). As a scale control, the leaf-conditioned raw vacua are approximately \(0.979817985906\) and \(0.978263126920\) in the two fixtures. The center and the other leaf remain conditioned here; these checks are neither a fully integrated native chain reader nor a signed exterior law.

