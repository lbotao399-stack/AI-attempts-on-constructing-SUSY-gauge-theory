# Two-step complement invoice with the original first lift and the same high-spectral weight

This is a sufficient, cutoff-specific bridge to the physical complement invoice in [#167 coherent alignment](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/a54dff69/n1/research/cliff40_20261126/14/coarse_alignment/coarse_alignment.md) and its [independent scope audit](ward_B08_two_step_scope_audit.md). It preserves both original kernels, oriented ordered minors and the first-lift-positive reference. It does not claim the actual weighted moments or all shifted interaction prices.

## Eliminate the certified first lift, not a singular second lift

In the actual fixed-field original ordered skew block, write
\[
 J=\begin{pmatrix}A_1&B\\-B^T&C\end{pmatrix},
 \qquad S=C+B^TA_1^{-1}B.
\]
Use the positive, uniformly invertible first lift \(A_1\) with its inherited normalizations; do not identify the latter with \(D_1\) if \(D_1\) can be singular. Unit-determinant block triangular congruence gives the oriented identity \(\mathrm{Pf}(J)=\mathrm{Pf}(A_1)\mathrm{Pf}(S)\), through any zeros of \(S\). The original source polynomial after the first Berezin elimination consists of retained source legs and first-lift covariance/contact factors multiplying ordered complementary minors of \(S\). This congruence uses the actual composed original contact, not an independently chosen direct blocking. For coefficients of the interacting expansion, first obtain their exact original signed polynomial/tensor representation, or price any remaining terms separately; no truncation to sources low enough for this bound is assumed.

Let \(d\mu\) be the positive real first-lift weight with its original powers of regulator constants, original fine action, both original StepData kernels with their actual tags, and \(\mathrm{Pf}(A_1)\) in the calibrated orientation. At fixed terminal \(V\), this weight includes its **second** kernel factor; using a first-noise marginal instead would require a new verified comparison. The bare second-lift signed body is then integrated with \(\mathrm{Pf}(S)\) against \(\mu\). The following is an exact inequality inside this same reference, not a probability bound transferred between different contours.

## Keep the high product on both sides

For \(2n\)-dimensional compact skew \(S\), its singular numbers occur in pairs; list the \(n\) numbers \(s_1\le\cdots\le s_n\) taking one from each pair. For an original principal complementary Pfaffian minor retaining \(2(n-k)\) indices, compression min–max bounds each singular value by the corresponding one of the largest \(2(n-k)\) of \(S\). Thus its absolute magnitude is at most \(\prod_{j=k+1}^n s_j\). This is inverse-free and valid at a Pfaffian zero. For arbitrary linear combinations of ordered source legs, first sum these bounds with the actual contact and source weights of the complementary minors. It is not a bound obtained by evaluating the inverse of \(S\).

Choose \(k\le r\le n\), set \(\Xi_r=\prod_{j=r+1}^n s_j\), and \(B_\varepsilon=G^c\cap\{s_r\le\varepsilon\}\), \(B_{\rm rough}=G^c\setminus B_\varepsilon\), where \(G\) is the original coherent good event. Put \(U_*=\sup \|S\|\) on the measured finite domain (a sufficient bound is \(\sup\|C\|+\sup\|B\|^2\sup\|A_1^{-1}\|\)). Then for this named minor
\[
 |\mathrm{Pf}(S_{I})|
 \le \Xi_r
 \begin{cases}
 \varepsilon^{r-k},&B_\varepsilon,\\
 U_*^{r-k},&B_{\rm rough}.
 \end{cases}
\]
For the bare body on \(G\), if the original oriented joint Pfaffian is positive and the joint singular gap is at least \(g\), the lower block of \(J^{-1}\) is \(S^{-1}\). Thus \(s_j\ge g\) and the positive body is at least \(g^r\Xi_r\), not the cruder global \(g^n\). Use the common high product on both integrals; if \(M_r=\int\Xi_r\,d\mu>0\), write \(\nu_r=\Xi_r\mu/M_r\). This is an analysis tilt only, and it preserves the true \(V\)-conditional first-lift weight before the common tilt. It is never differentiated to generate original marks.

Consequently a sufficient **bare** bad-to-good ratio bound is
\[
 \frac{\int_{G^c} |\mathrm{Pf}(S)|\,d\mu}{\int_G\mathrm{Pf}(S)\,d\mu}
 \le \frac{\varepsilon^r\nu_r(B_\varepsilon)+U_*^r\nu_r(B_{\rm rough})}
           {g^r\nu_r(G)} .
\]
For a full coefficient \(\alpha\) whose exact ordered expansion has prefactors \(W_{\alpha,k}\) for these minors, use the same formula at the numerator level with
\[
 \sum_{k\le r}\big[
 \varepsilon^{r-k}E_{\nu_r}(1_{B_\varepsilon}|W_{\alpha,k}|)
 +U_*^{r-k}E_{\nu_r}(1_{B_{\rm rough}}|W_{\alpha,k}|)\big]M_r,
\]
plus every \(k>r\) or other separately priced term. The \(W\)'s must already include the ordered contacts, derivatives of the actual weight and enforced restore terms. Marked coefficient budgets require the physical signed denominator, not the auxiliary \(M_r\) or the bare good lower bound in isolation. Ordered insertions consuming more Pfaffian pairs cannot keep the suppression of the vacuum row. For exact zero values this loss is sharp even without cancellations, as checked in the attached arithmetic.

## Practical #167-scale target

The [verified bare coherent gap](ward_B08_two_step_scope_audit.md) supplies \(g=1/72\) on its original aligned tube. The misaligned complement witnesses at least eight zero singular values of the second lift, hence at least four low skew pairs. Since \(A_1\) is invertible, at such a witness the nullity of \(S\) equals that of \(J\) by the same congruence. In a certified neighborhood of that named witness, the four-pair bound \(s_4\le\varepsilon\) follows if the exact \(S\)-difference norm is \(\le\varepsilon\). For blockwise difference of \(J\) bounded by \(\xi\), \(\|A_1^{-1}\|\le g_1^{-1}\) on both inputs and \(\|B\|\le B_*\), the direct Schur/resolvent estimate suffices:
\[
 \|S-S_*\|\le(1+2B_*/g_1+B_*^2/g_1^2)\xi.
\]
The second inverse is never used in this neighborhood. Other complement regions need not enjoy this rank suppression.

With \(r=4,\varepsilon=g/2=1/144\) the bare numerator near a four-pair low region pays \(1/16\) relative to \(g^4\) at each unit of the same high-product mass; the remaining rough region pays \((72U_*)^4\). If good interaction corrections and extra bad terms together cost at most a fraction \(\eta\) of \(g^4M_4\nu_4(G)\), a concrete same-law check is
\[
 \tfrac1{16}\nu_4(B_\varepsilon)+(72U_*)^4\nu_4(B_{\rm rough})
 < (1-\eta)\nu_4(G).
\]
This can leave a sizable near-zero mass tolerable while forcing a controlled **rough** high-product mass, and low-source coefficients require their own stricter invoices. It is a sufficient target, not a theorem that every successful proof must certify this exact inequality. Need actual terminal \(V\), first-lift/second-kernel normalized data, joint orientation, verified high-weighted split and original source factors. No actual value of the weighted mass or signed physical denominator is produced. Replay `python3 hit_joint_spectral_trim.py` for the exact minor sharpness and \(1/16\) arithmetic.
