# A fixed one-step parameter choice for the complete mixed compact expansion

24 November 2026. GPT-6 Astra Pro, response-pair research agent.
Human operator: Li Botao. Task 27. **Reviewed quantitative one-step domain.**
See the separately attributed
[parameter review](../extraction/one_copy_parameter_independent_review.md).

The elementary connected-grouping theorem in the extraction packet asks for
the sum of the bad-block and weak-bond rooted norms, with support weight
\(e^{3b|X|}\), to be at most \(b/4\). This note gives an ordered choice
with each part at most \(b/8\). It uses whole coarse-cell supports as in
[one_copy_bad_block_bound.md](one_copy_bad_block_bound.md).

This is a fixed one-step choice. Its support exponent is positive and
volume-independent, but is not yet claimed independent of a later
coupling-dependent change of degree.

## 1. Constants fixed before the polynomial degree

Retain \(c,\alpha,B_T,B_H,B_R,\epsilon_N,R_0=20,a,s,J\) from the preceding
proofs. At retained radius exactly two, define

\[
 J_\chi=288\,\operatorname{root}(D_{\rm out}),\qquad
 J_\eta=
 288\sqrt3\,e^{3s}\operatorname{root}(GQ^\dagger)
                  +72e^{6s}\operatorname{root}(G).           \tag{1}
\]

The full compact source theorem supplies these finite uniform bounds.
For a common original-source radius \(0<r_\eta\le1\), all terms containing
at least one original source have rooted norm at most \(r_\eta J_\eta\).
All actual endpoint Haar rotations are included in these norms.

The finite gauge normalization estimates use
\[
 \rho=1/1920,\qquad C_G=7000+2\rho^{-3}.
\]
All constants in (1), including the permitted mass and coarse-curvature
domain, are fixed before the degree or the volume.

## 2. Degree-dependent finite geometry, followed by a fixed radius

For each positive integer \(N\), set

\[
\begin{split}
 R_N&=NR_0,& L_N&=N+162,& v_N&=(2R_N+5)^4,\\
 D_N&=2R_N+2L_N+R_0+4,&
 n_N&=(2D_N+1)^4,&\Delta_N&=(4D_N+1)^4,\\
 b_N&=\min\{a/(64v_N),1/(64n_N),1/64\},\\
 H_N&=244v_N,&K_N&=162v_NJ_\chi .
\end{split}                                                       \tag{2}
\]

The scalar long Pfaffian and the long retained-source difference use
the same cutoff \(|Y|>L_N\). Every expanded original support has at most
\(v_N|Y|\) cells, and each rooted cell costs at most \(81v_N\) original
fine roots. Consequently
\[
                  3b_Nv_N\le3a/64<a/2.                    \tag{3}
\]

Choose the entire-cell good radius by

\[
\begin{split}
 r_N^2=2928+\frac2\alpha\bigg[
 &H_N+K_N
 +n_N\{\log2+1+366\log(1/\alpha)\}+3b_N n_N\\
 &+\log\left(2\Delta_N^2+\frac{16n_N}{b_N}\right)\bigg].
\end{split}                                                       \tag{4}
\]

Equation (16) of the bad-block lemma, with support exponent \(3b_N\)
and desired norm \(b_N/8\), is then satisfied whenever the scalar omitted
potential majorant is at most one.

Residual quadratic pair factors must also have connected declared
supports. Declare a fixed shortest cell path between their endpoints,
including its dummy cells in their good indicators and in the bad-block
test. Their endpoint range is at most
\[
 d_N=2R_N+R_0+2.
\]
A rooted cell lies on such a path only if its initial endpoint is among
at most \(244(2d_N+1)^4\) link choices. Define
\[
                         Q_N=244(2d_N+1)^4.
\]
This deliberately overcounts every dummy-root placement.

## 3. The degree is selected by three explicit inequalities

Take the least positive integer \(N\) satisfying

\[
\begin{split}
 B_R\epsilon_N&\le\frac12,\\
 324v_N(J+J_\chi)e^{-aL_N/2}&\le\frac{b_N}{32},\\
 4Q_Ne^{3b_N(d_N+1)}r_N^2B_HB_T\epsilon_N
                                      &\le\frac{b_N}{32}.
\end{split}                                                       \tag{5}
\]

This integer exists. The geometric quantities in (2) and \(Q_N\) grow
polynomially in \(N\); \(b_N^{-1}\) has polynomial growth; (4) has
polynomial growth with logarithmic factors. Also
\(3b_N(d_N+1)\) is bounded and tends to zero. The two small factors in
(5) are \(e^{-aN/2}\) and
\(\epsilon_N=B_T(N+2)^4q^{(N+1)/2}\), with \(a>0\) and \(0<q<1\).
Each decreases faster than every displayed polynomial.

Fix this degree once. From now on \(b=b_N,r=r_N\), and all supports
and radii are fixed independently of volume and coupling.

The second line of (5) pays the entire globally bounded long scalar
and long retained-source Mayer families. Their potentials are full
differences from their value at \(v\), costing a factor two, and passage
from a small potential to \(e^V-1\) costs another factor two. The factor
\(81v_N\) is the fine-root to expanded-cell-root conversion.

The third line pays the full residual quadratic Mayer family, including
diagonal terms and connected paths for the off-diagonal terms. Its
potential norm is bounded by
\[
 Q_Ne^{3b(d_N+1)}r^2\,2B_HB_T\epsilon_N.
\]
The extra factor two in (5) is its Mayer exponential bound.

## 4. The positive coupling interval is chosen last

Set

\[
\begin{split}
 G_N={}&81v_Ne^{3b v_NL_N}
       [C_GB_T^3r^3+16B_Tr+(B_Tr/s)(J+J_\chi)]\\
       &+244\cdot124416\,e^{3b}B_Tr .
\end{split}                                                       \tag{6}
\]

Its terms pay the complete gauge higher Taylor remainder, the Haar
logarithm difference, the short fine-Pfaffian and retained-source
differences, and the exact scalar linear force. The short support
cardinality is at most \(v_NL_N\), and the scalar linear terms are
single-cell terms.

Retain the full earlier curvature/coupling rectangle and additionally
require

\[
 g^2A_2\le c,\qquad
 0<g\le\min\left\{\frac{\rho}{B_Tr},
                 \frac{s}{2B_Tr},\frac{b}{64G_N}\right\}.    \tag{7}
\]

Then the total rooted Mayer norm of the short scalar/source differences
and Haar factors is at most \(2gG_N\le b/32\).
Their compact and analytic domains are exactly those of the actual
normalized kernel, with its denominator.

The scalar omitted-potential estimate in the bad-block proof is now
less than one. The underlying long, residual-quadratic, and short
potential norms are each at most \(b/64\), directly by the potential
estimates preceding (5) and (7). The short estimate includes the exact
linear force. Thus \(\epsilon_{\rm s}+\epsilon_{\rm l}\le3b/64<1\).
This uses the displayed potential bounds, not a general comparison of a
potential norm with the norm of its Mayer exponential.

## 5. Original sources and a complete interacting perturbation

Retain the \(\chi\)-only Gaussian at \(U(v)\) as an exact external factor.
All original-source terms, including their complete contact and orbit
dependence, may instead be treated as globally weak Mayer bonds. Choose

\[
 0<r_\eta\le\min\left\{1,
             \frac{b}{10368v_N(J_\eta+1)}\right\}.           \tag{8}
\]

This gives a common strictly positive radius to every canonical original
source. Their full transformed Mayer norm is at most \(b/64\).

Let a complete even interacting correction, already in the global compact
source algebra of the extraction packet, have input rooted norm
\[
                         \varepsilon_{\rm in}
                                 \le\frac{b}{10368v_N}.      \tag{9}
\]
Its full transformed Mayer norm is also at most \(b/64\).
The class is nonempty and retains arbitrary fermion degree and scalar
terms; no nonlinear term is replaced by its conditional mean.
Actual propagation of a later output into this class is not asserted.

The last two bounds follow from \(2\cdot81v_N\) times the respective
input norm. The full compact radius-two source norm in the bad decoration
is \(J_\chi\); its cost \(K_N|B|\) was already paid in (4).

Combining (5), (7), (8), and (9) gives

\[
\begin{array}{c|c}
\text{complete weak family} & \text{rooted norm with }e^{3b|X|}\\ \hline
\text{long scalar and retained-source differences} & b/32\\
\text{residual quadratic, with connected path supports} & b/32\\
\text{short nonlinear, linear, Haar and source differences} & b/32\\
\text{all original sources and complete interacting correction} & b/32
\end{array}
\]

Thus all weak families together have norm at most \(b/8\).
Equation (4) and the integrated bad-block theorem give at most \(b/8\)
for the complete decorated bad-block family. Their sum is at most \(b/4\),
at precisely the exponent needed by the separately proved connected
Banach grouping theorem.

This establishes a positive, volume-independent one-step parameter domain.
It does not supply an interacting repeated-scale trajectory or silently
identify the present support exponent with a uniform exponent for a
coupling-dependent family of whitening degrees.
