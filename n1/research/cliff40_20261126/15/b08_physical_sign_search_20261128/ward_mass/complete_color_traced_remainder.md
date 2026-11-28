# Complete color trace of the temporal-clover quadratic remainder

28 November 2026. Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro,
`/root/ward_mass`. Original Wilson–Majorana B08.3; Issue 149,
`cliff40-15`; input `db0a458c9ade46752a5707064ee9f1e0166d0bdb`.

This calculation continues the exact link-product rule derived by
`/root/acceptance_audit` and `/root`. It retains the complete original
coherent source, four spinor outputs, and both incident links. It proves
an operator identity, not a sign or smallness of its original integrated
thermal expectation. The earlier kinetic proof is frozen separately.

## 1. Exact one-bond scalar and vector parts

In the original product convolution \(K=\prod_eK_e\), use
\(\partial_\beta^{(e)}K\) to mean differentiation of its single factor
\(K_e\), with every other factor and the source held unchanged. Thus
its kernel is exactly

\[
(\partial_\beta^{(e)}K)(U,V)
=\left(\frac12\operatorname{tr}_2(U_e^{-1}V_e)-1\right)K(U,V).
\tag{1}
\]

This is a mark on the original kernel at its unchanged coupling. For
the original skew derivatives, left multiplication is
\(L_e^jf(U)=\left.\frac{\mathrm d}{\mathrm dt}
f(e^{tT_j}U_e)\right|_{t=0}\), and right multiplication is
\(R_e^jf(U)=\left.\frac{\mathrm d}{\mathrm dt}
f(U_ee^{tT_j})\right|_{t=0}\). With the original
\(T_j=-i\sigma_j/2\), their exact Lie brackets are

\[
[L_e^j,L_e^k]=-\sum_\ell\epsilon_{jk\ell}L_e^\ell,
\qquad
[R_e^j,R_e^k]=\sum_\ell\epsilon_{jk\ell}R_e^\ell.
\tag{2}
\]

For example, applying the first commutator to the entire link matrix
gives \((T_kT_j-T_jT_k)U_e\), fixing the minus sign without a
convention assumption.

The complete fundamental matrix algebra gives

\[
T_jT_k=-\frac{\delta_{jk}}4I_2
       +\frac12\sum_\ell\epsilon_{jk\ell}T_\ell,
\quad
\operatorname{tr}_2(T_jT_k)=-\frac{\delta_{jk}}2,
\quad
\operatorname{tr}_2(T_jT_kT_\ell)
=-\frac{\epsilon_{jk\ell}}4.
\tag{3}
\]

Direct differentiation of the complete Wilson kernel, followed by (3),
therefore gives both complete matrix identities

\[
\boxed{\begin{aligned}
U_eKU_e^{-1}-K
&=(\partial_\beta^{(e)}K)I_2
 -\frac4\beta\sum_jT_jL_e^jK,\\
U_e^{-1}KU_e-K
&=(\partial_\beta^{(e)}K)I_2
 +\frac4\beta\sum_jT_jR_e^jK.
\end{aligned}}
\tag{4}
\]

Both sides act on the full original kinematic gauge/Fock space with
the same two auxiliary fundamental indices. The terms in (4) commute
with K because K is central in each complete link convolution. The
full local source between two copies of (4) generally does not commute
with those terms.

## 2. Exact outgoing and incoming color traces

For compactness in this section only, \(vF_\kappa[\lambda^j]\) means
the complete original source at the same fixed current site x. All its
spinor positions remain open. A commutator
\([L_e^k,vF_\kappa[\lambda^j]]\) is multiplication by the derivative
of that entire coefficient, including the spatial Wilson density,
the complete canonical density, and the coherent source row.

Multiplying every term of (4) and then taking the complete trace (3)
gives for the outgoing bond

\[
\begin{aligned}
&\operatorname{tr}_2\!\left[
 T_j(U_eKU_e^{-1}-K)vF_\kappa[\lambda^j]
             (U_eKU_e^{-1}-K)\right]\\
={}&\frac2\beta\left[
 (\partial_\beta^{(e)}K)vF_\kappa[\lambda^j]L_e^jK
 +L_e^jK vF_\kappa[\lambda^j](\partial_\beta^{(e)}K)
 \right]\\
&+\frac4{\beta^2}K vF_\kappa[\lambda^j]L_e^jK\\
&-\frac4{\beta^2}K
 \sum_{k,\ell}\epsilon_{k\ell j}
 [L_e^k,vF_\kappa[\lambda^j]]L_e^\ell K .
\end{aligned}
\tag{5}
\]

The incoming bond, based in its original right color frame, gives

\[
\begin{aligned}
&\operatorname{tr}_2\!\left[
 T_j(U_b^{-1}KU_b-K)vF_\kappa[\lambda^j]
             (U_b^{-1}KU_b-K)\right]\\
={}&-\frac2\beta\left[
 (\partial_\beta^{(b)}K)vF_\kappa[\lambda^j]R_b^jK
 +R_b^jK vF_\kappa[\lambda^j](\partial_\beta^{(b)}K)
 \right]\\
&-\frac4{\beta^2}K vF_\kappa[\lambda^j]R_b^jK\\
&-\frac4{\beta^2}K
 \sum_{k,\ell}\epsilon_{k\ell j}
 [R_b^k,vF_\kappa[\lambda^j]]R_b^\ell K .
\end{aligned}
\tag{6}
\]

To see the full cancellation explicitly, the vector-vector part before
using (2) is

\[
-\frac4{\beta^2}\sum_{k,\ell}\epsilon_{k\ell j}
 L_e^kK vF_\kappa[\lambda^j]L_e^\ell K.
\]

Move only K past its commuting Haar derivatives, and apply the product
rule to the complete middle coefficient. The result is

\[
\begin{aligned}
\sum_{k,\ell}\epsilon_{k\ell j}
 L_e^kK vF_\kappa[\lambda^j]L_e^\ell K
={}&K\sum_{k,\ell}\epsilon_{k\ell j}
 [L_e^k,vF_\kappa[\lambda^j]]L_e^\ell K\\
&-K vF_\kappa[\lambda^j]L_e^jK.
\end{aligned}
\tag{7}
\]

The minus sign is precisely the left bracket in (2). The right bracket
changes this last sign for (6). Consequently the symmetric second-order
Haar derivative disappears from this vector-vector part. The kinetic
score cross terms in (5)–(6) remain in their exact order.

## 3. The entire current remainder, with every coefficient

Restore \(M_g=(vF_\kappa)^{1/2}\) and
\(T=(2\kappa)^{-6N^3}M_gKM_g\). The complete electric current
from the original four-leaf formula is

\[
T_{\chi^E}
=\frac{(2\kappa)^{-12N^3}}\beta M_gK
\sum_{x,i,j}\gamma_0\gamma_i
\{L_e^j+R_b^j,vF_\kappa[\lambda^j(x)]\}KM_g.
\tag{8}
\]

For each x and i, \(e=(x,i)\), \(b=(x-e_i,i)\). The quadratic
part of the exact discrete link-product rule is the full expression

\[
\begin{aligned}
\frac12\sum_{x,i,j}\gamma_0\gamma_i
\operatorname{tr}_2\Bigl[T_j\bigl(&
 -(U_eTU_e^{-1}-T)\widehat\lambda^j_\kappa(x)
                      (U_eTU_e^{-1}-T)\\
&+(U_b^{-1}TU_b-T)\widehat\lambda^j_\kappa(x)
                      (U_b^{-1}TU_b-T)\bigr)\Bigr].
\end{aligned}
\tag{9}
\]

Here \(\widehat\lambda^j_\kappa=F_\kappa^{-1/2}
F_\kappa[\lambda^j]F_\kappa^{-1/2}\), so the full middle coefficient
after removing the two neighboring \(M_g\) factors is exactly
\(vF_\kappa[\lambda^j]\). Substituting all of (5) and (6) into (9),
and using \(2fD=\{D,f\}-[D,f]\) for this complete coefficient,
gives its exact value

\[
\begin{aligned}
{}-&\frac1\beta T_{\chi^E}\\
{}+&\frac{(2\kappa)^{-12N^3}}{\beta^2}M_gK
\sum_{x,i,j}\gamma_0\gamma_i
[L_e^j+R_b^j,vF_\kappa[\lambda^j(x)]]KM_g\\
{}-&\frac{(2\kappa)^{-12N^3}}\beta M_g
\sum_{x,i,j}\gamma_0\gamma_i\Bigl[
(\partial_\beta^{(e)}K)vF_\kappa[\lambda^j(x)]L_e^jK
+L_e^jK vF_\kappa[\lambda^j(x)](\partial_\beta^{(e)}K)\\
&\hspace{40mm}
+(\partial_\beta^{(b)}K)vF_\kappa[\lambda^j(x)]R_b^jK
+R_b^jK vF_\kappa[\lambda^j(x)](\partial_\beta^{(b)}K)
\Bigr]M_g\\
{}+&\frac{2(2\kappa)^{-12N^3}}{\beta^2}M_gK
\sum_{x,i,j,k,\ell}\gamma_0\gamma_i\epsilon_{k\ell j}
\Bigl(
[L_e^k,vF_\kappa[\lambda^j(x)]]L_e^\ell
-[R_b^k,vF_\kappa[\lambda^j(x)]]R_b^\ell
\Bigr)KM_g .
\end{aligned}
\tag{10}
\]

Every factor in (10) is retained. In particular, the displayed
\(-\beta^{-1}T_{\chi^E}\) is one term of the exact remainder, and
does not assert that the rest is small or vanishes. The original
source row is gauge dependent; its derivative cannot be discarded.

## 4. Exact scope for the physical tuning problem

The proof uses identities on complete smooth gauge/Fock sections.
The factors K and their differentiated kernels give the same bounded
marked operators as the original compact source integral. All gamma
matrices act on the full open spinor index. After the original sums
and color trace, the same gauge-invariant original current is inserted
in the physical thermal trace with its original odd ordering.

The one-bond logarithmic kinetic score in the cross terms is unbounded
over the complete original representation family. The complete
differentiated source contains the original spatial gauge force and
fermionic density derivatives. Thus (10) exposes the supplier required
for a relative estimate but does not furnish one. Replacing either by
a vacuum number would omit marked correlations. The numerator signs,
nonzero original determinant at a root, and the original N-scaled mass
limit remain open.

Sources: the source-pinned original physical response and current
theorems in `sources/`; the separately authored exact complete temporal
clover link-product rule in the sibling acceptance directory. This
file adds the full color-trace reduction (5)–(10), with the conventions
in (1)–(4) checked explicitly. No score credit is requested.
