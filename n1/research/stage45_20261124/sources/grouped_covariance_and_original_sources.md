# Linear growth of the full grouped covariance and complete physical source scaling

24 November 2026. Human operator: Li Botao. Author: ChatGPT,
GPT-6 Astra Pro, source subagent `/root/quartic`.
Task and input: `work_packet.md`. Independent AI review is required.

This is a theorem for the actual zero-mass free family on flat compact
backgrounds, with arbitrary allowed holonomies. Every fine alias, every
spinor and color, the complete conditional covariance, and all original
source coefficients remain. It supplies a reference estimate; it is not
a signed critical-mass or interacting source theorem.

## 1. Exact complete matrices

Use the notation of
[grouped_free_mean.md](../grouped_free_mean.md).
The starting free depth is \(b=3^j\), the grouped block is \(L=3^k\ge3\),
and \(c_L=(1-L^{-1})/2\). For the full conditional covariance and mean,
write
\[
\begin{split}
\mathcal R_{b,L}
 &=\left(D_b+\frac2{L-1}Q_L^\dagger Q_L\right)^{-1},\\
\mathcal M_{b,L}
 &=\frac{2\sqrt L}{L-1}\mathcal R_{b,L}Q_L^\dagger .
\end{split}                                                   \tag{1}
\]
The Gaussian covariance is \(\mathcal R_{b,L}C^{-1}\).
These are the exact composed physical kernels.

At a real coarse Bloch momentum \(p\), retain the entire \(L^4\)-alias
matrix. The centered averaging coefficient is the real scalar
\[
q_\ell=\prod_{\mu=0}^3q_L(p_\mu,\ell_\mu),\qquad
w_\ell=q_\ell^2,\qquad\sum_\ell w_\ell=1 .
\]
Its zero alias has
\[
q_0\ge(2/\pi)^4,\qquad w_0\ge(2/\pi)^8.                        \tag{2}
\]
Indeed
\(\sin(|p_\mu|/2)\ge|p_\mu|/\pi\) and
\(L\sin(|p_\mu|/(2L))\le|p_\mu|/2\);
the value at zero is taken by continuity.

For \(\ell\ne0\), the centered fine momentum
\((p+2\pi\ell)/L\) has norm at least
\(\pi\max_\mu|\ell_\mu|/L\). The complete earlier free bound gives
\[
\left\|G_b\!\left(\frac{p+2\pi\ell}{L}\right)\right\|
 \le\frac12+\frac{L}{2\max_\mu|\ell_\mu|}
 \le L .                                                      \tag{3}
\]
For the initial Wilson member \(b=1\), its contact is absent and the
stronger right-hand bound is \(L/2\).

Set
\[
E=c_LI+\frac1L\sum_{\ell\ne0}w_\ell
        G_b\!\left(\frac{p+2\pi\ell}{L}\right).
\]
This sum includes every nonzero alias. Therefore
\[
\|E\|\le3/2,\qquad
G_{bL}(p)=E+\frac{w_0}{L}G_b(p/L),\qquad
\|D_{bL}(p)\|\le3.                                            \tag{4}
\]
For \(b=1\), \(\|E\|\le1\).

## 2. Cancel the physical pole in every block

First work off the physical zeros. Woodbury gives the full alias
covariance
\[
\mathcal R_{b,L}
=\operatorname{diag}_\ell G_b((p+2\pi\ell)/L)
-\frac1L
 \operatorname{diag}_\ell G_b((p+2\pi\ell)/L)
 q^\dagger D_{bL}(p)q
 \operatorname{diag}_\ell G_b((p+2\pi\ell)/L).                  \tag{5}
\]
The two diagonal inverse factors in (5) are not replaced by adjoints.
No normality of the whole conditional matrix is assumed.

For clarity, organize the complete matrix into its zero-alias block
and the matrix of all remaining aliases. Every block is retained.
Substitute
\(G_b(p/L)=L(G_{bL}-E)/w_0\) before taking a norm.
The zero-zero block is exactly
\[
(\mathcal R_{b,L})_{00}
       =\frac L{w_0}\bigl(E-E D_{bL}E\bigr).                   \tag{6}
\]
The zero-rest block is
\[
-\frac1{q_0}(I-E D_{bL})
       q_{\ne0}\operatorname{diag}_{\ell\ne0}G_b((p+2\pi\ell)/L),
                                                               \tag{7}
\]
and the rest-zero block has the corresponding reversed matrix order
\[
-\frac1{q_0}
 \operatorname{diag}_{\ell\ne0}G_b((p+2\pi\ell)/L)
 q_{\ne0}^\dagger(I-D_{bL}E).                                  \tag{8}
\]
The rest-rest block is the full restriction of (5), not just its
diagonal part. Equations (3)--(8) bound these four operator blocks by
the entries of
\[
L\begin{pmatrix}
 33/(4w_0)&11/(2\sqrt{w_0})\\
 11/(2\sqrt{w_0})&4
\end{pmatrix}.                                                \tag{9}
\]
This numerical matrix is positive: its determinant is
\(11/(4w_0)>0\). Its norm is at most its trace.
The block norm inequality therefore proves
\[
\boxed{\quad
\|\mathcal R_{b,L}\|
 \le\left[\frac{33}{4}(\pi/2)^8+4\right]L
 <327L .
\quad}                                                       \tag{10}
\]
The last strict inequality follows from \(\pi^2<10\):
its bracket is less than \(20881/64<327\).

For \(b=1\), the complete block majorant improves to
\[
L\begin{pmatrix}
 4/w_0&2/\sqrt{w_0}\\
 2/\sqrt{w_0}&5/4
\end{pmatrix}.
\]
Its determinant is \(1/w_0>0\). Consequently
\[
\boxed{\quad
\|\mathcal R_{1,L}\|
 \le[4(\pi/2)^8+5/4]L<158L .
\quad}                                                       \tag{11}
\]
Equations (6)--(8) have no physical inverse pole. They extend through
every physical zero. The complete lifted matrix was already proved
invertible in the grouped-gap theorem, so these continuations are its
same full inverse. No zero fiber is omitted.

## 3. The full mean operator

In the complete alias representation the exact mean equals
\[
\mathcal M_{b,L}
 =L^{-1/2}\operatorname{diag}_\ell G_b((p+2\pi\ell)/L)
                         q^\dagger D_{bL}(p).
\]
Its zero-alias block, after the same pole cancellation, is
\[
\frac{\sqrt L}{q_0}(I-E D_{bL}).
\]
The remaining full column of blocks has norm at most \(3\sqrt L\).
The squared norm of the complete column is bounded by the sum of the
two squared block bounds. Thus
\[
\boxed{\quad
\|\mathcal M_{b,L}\|
 \le\sqrt{121(\pi/2)^8/4+9}\,\sqrt L
 <35\sqrt L .
\quad}                                                       \tag{12}
\]
For the original Wilson member,
\[
\boxed{\quad
\|\mathcal M_{1,L}\|
 \le\sqrt{16(\pi/2)^8+9/4}\,\sqrt L
 <26\sqrt L .
\quad}                                                       \tag{13}
\]
The rational bounds are \(76201/64<35^2\) and \(2509/4<26^2\),
respectively.

These are Hilbert-space operator bounds on the complete mean. They
complement the small scalar-entry row estimate at the fixed grouping
\(L=3^{64}\); they are not that differently normalized row estimate.
Flat holonomies merely shift the full real momentum list, so all
constants apply unchanged to them and to every compatible finite torus.

## 4. Every original Gaussian source and its physical power

Now start with the original Wilson member, block by \(b=3^j\ge3\),
and keep a fixed physical terminal spacing \(R=ab\).
Let \(F_i(a)\) be any finite list of original full source rows, with
prescribed radii \(\rho_i\), satisfying
\[
\|F_i(a)\|_2\le\sqrt a\,u_i,\qquad
U_{\rm source}=\sum_i\rho_i u_i<\infty.                        \tag{14}
\]
The rows may depend on the fixed flat compact background, provided
(14) holds uniformly. Their full spinor/color contraction is retained.

For example, a complete physically smeared spinor row has
\(F_i(a;x)=a^{5/2}f_i(ax)\), with its actual unitary gauge transports.
Then
\[
\|F_i(a)\|_2^2
=a\left[a^4\sum_x\|f_i(ax)\|_2^2\right],
\]
so the bracket supplies \(u_i^2\). This is the original
\(a^{-3/2}\) physical fermion factor and the \(a^4\) integration weight;
no field power has been changed.

Complete Gaussian integration retains the exact scalar factor and
gives the original-source polynomial
\[
\exp\left[
 \eta^T F\mathcal M_{1,b}\chi
 -\frac12\eta^TF\mathcal R_{1,b}C^{-1}F^T\eta\right].            \tag{15}
\]
The minus sign is the fixed left-source convention. Formula (15)
includes every original contact and every source degree; it is the
full conditional identity, not a pairing truncation.

At terminal fermion row radius \(h\), (11), (13), (14) imply
\[
\boxed{\quad
\|(15)\|_{h,\rho}
 \le\exp\left[
   26h\sqrt R\,U_{\rm source}
       +79R\,U_{\rm source}^2\right].
\quad}                                                       \tag{16}
\]
For the linear term, \(26\sqrt b\,\sqrt a=26\sqrt R\).
For the complete quadratic contact, the coefficient norm is at most
\(\tfrac12(158b)(\sqrt a\,U_{\rm source})^2=79R U_{\rm source}^2\).
The exponential is estimated in the full exterior algebra.
There is no factorial from separately summing Wick pairings.

The source-free conditional Pfaffian and every normalization factor
remain exactly the ones in the grouped Gaussian identity. No physical
massless Pfaffian has been divided out in obtaining (16).
At \(j=0\) there is no conditional integration and its entire source
polynomial is the original exponential.

Equation (16) verifies a genuine cutoff-uniform all-degree reference
dictionary for arbitrary physical-resolution original linear rows,
not only rows constant on cells. Original local composites whose
physical row norms or coefficient counterterms diverge do not
automatically satisfy (14). Their complete transported polynomial
must still be bounded in the terminal theorem's prescribed norm.

## 5. A direct perturbation threshold, and its remaining geometric step

Let a complete grouped history be expressed in a consistent global
flat gauge chart. Assume every adjoint link at each of the \(k\) levels
differs in norm by at most \(\varepsilon\) from that flat history.
The complete covariantized current Dirac matrix then differs by at
most \(4S_1(e^{-\sigma})\varepsilon\).
Each original forest path has at most eight edges, so a one-step
coisometry differs by at most \(8\varepsilon\).
Telescoping the product of the \(k\) coisometries gives
\(\|Q_{\rm history}-Q_L\|\le8k\varepsilon\).
Both real coisometries have norm one, hence their Gram matrices
differ by at most \(16k\varepsilon\).

For the actual complete lifted matrix this proves
\[
\|\Delta L_{\rm grouped}\|
\le\left[4S_1(e^{-\sigma})+\frac{32k}{L-1}\right]\varepsilon.
\]
The explicit positive threshold
\[
\varepsilon\le
\frac1{654L[4S_1(e^{-\sigma})+32k/(L-1)]}                      \tag{17}
\]
therefore gives, by the resolvent identity,
\[
\|L_{\rm grouped}^{-1}\|\le654L.                              \tag{18}
\]
Every intermediate gauge field and every path in its actual
coisometry is included in (17).

A global chart is a stronger assumption than the intrinsic curved
GOOD domain. Extending (18) to that entire domain requires a
localization argument for the full squared norm, together with
consistent local gauges for all the grouped histories. Singular-value
bounds cannot simply be restricted to a finite box, unlike a positive
Hermitian-part bound. Neither (17) nor (18) asserts that missing
extension, an interacting source estimate, or a critical mass window.
