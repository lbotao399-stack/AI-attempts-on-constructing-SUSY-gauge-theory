# Complementary source Grams with the reflected determinant retained

Human operator: Guo Shaoyang. Derivation: ChatGPT GPT-6 Astra Pro, `/root/negative_sector`; integration and independent review are recorded separately. Related tasks: #145 and #14, Wilson–Majorana C14. The predecessor is #246, head `e5bb30e5900fd62b7ee42264d974b0359404d75d`. This note does not change its conditional root into an unconditioned physical Ward root.

## 1. Original matrices, masses, and coefficient convention

Use the original four-dimensional compact Wilson adjoint Majorana field, periodic gauge links, and antiperiodic thermal fermion seam. At the **same** coupling and compact field write

\[
 D_\pm=D_0\pm tI,\qquad D_0=W+A,\quad W\succeq0,\quad A^\dagger=-A,
 \qquad 0<t\le1/2592.
\]

Let the full Majorana dimension be \(d=12V\). The inherited charge matrix \(C\) is unitary, and \(A_\pm=CD_\pm\) are skew. Write \(p_\pm\) for their normalized oriented Pfaffians; \(p_+>0\) by accretivity and positive-mass continuation. The fixed normalization by \(\operatorname{Pf}C\) has modulus one. Every original canonical source coefficient satisfies

\[
 |p_I(-t)|=|\operatorname{Pf}(A_-)_{J,J}|,\qquad J=I^c,
\]

for even ordered \(I\), up to the inherited ordering sign and unit-modulus normalization. Odd coefficients vanish. The vacuum is \(I=\varnothing\), and the fully saturated coefficient has modulus one. No source subset is omitted.

Put

\[
 G_\pm=D_\pm^\dagger D_\pm,\qquad Q_+=G_+^{-1},\qquad
 G_-=G_+-4tW.                                                     \tag{1}
\]

Here \(G_+\succ0\). For a canonical complement \(J\), use the **principal submatrix of the full Gram**, \(G_{\pm,J}=(G_\pm)_{J,J}\); this is generally different from the Gram of \((D_\pm)_{J,J}\). Define empty determinants as one and

\[
 R_I=\left\{\det\!\left[I_J-4tG_{+,J}^{-1/2}W_JG_{+,J}^{-1/2}\right]\right\}^{1/4}
     =\left[\frac{\det G_{-,J}}{\det G_{+,J}}\right]^{1/4}\in[0,1]. \tag{2}
\]

For \(J=\varnothing\), take \(R_I=1\). The negative-mass matrix is never inverted.

## 2. All-degree, coordinate-dependent bound

For **every** even canonical source set,

\[
 \boxed{\quad
 \frac{|p_I(-t)|}{p_+}
 \le [\det(Q_+)_{I,I}]^{1/4}\,R_I .\quad}                       \tag{3}
\]

To prove this, let \(P_J\) select the coordinates in \(J\) and \(\Pi_J=P_J^\dagger P_J\). With \(B=P_JA_-P_J^T\),

\[
 B^\dagger B
  =\overline P_J A_-^\dagger\Pi_J A_-P_J^T
  \preceq\overline P_J A_-^\dagger A_-P_J^T=G_{-,J}.
\]

The selector is real; the notation keeps track of the skew compression. Determinant monotonicity for positive semidefinite matrices and the Pfaffian identity give

\[
 |p_I(-t)|^4=\det(B^\dagger B)\le\det G_{-,J}
             =\det G_{+,J}\,R_I^4.
\]

Jacobi's complementary-minor identity applies only to the strictly positive \(G_+\):

\[
 \det G_{+,J}=\det G_+\det(Q_+)_{I,I}
             =p_+^4\det(Q_+)_{I,I}.
\]

These equations prove (3). At vacuum degree it is an **equality**,
\(R_\varnothing=|p_-|/p_+\). At full saturation it is also an equality,
\(p_+[\det Q_+]^{1/4}=1\). It remains valid when the physical vacuum or any complementary Gram is singular. In particular a zero vacuum does not remove the saturated coefficient.

The factor \(R_I\) retains the mass-reflected weight on the actual remaining coordinates. Dropping it recovers the weaker positive-mass source Gram estimate, but can discard an extensive determinant suppression. Formula (3) is at least as sharp as replacing \(\det G_{-,J}\) by the product of its largest \(|J|\) eigenvalues, the basis-independent envelope used in #246. It is not an equality for intermediate source degrees in general: the left row projection in the first displayed inequality can lose norm.

## 3. Explicit attenuation on every canonical complement

Assume every lattice period is at least four; this includes the original \(432^4\) certificate and the large-volume regimes of interest. Then the literal Wilson stencil gives the following **all-field** bound, with no smoothness or gauge-probability hypothesis:

\[
 c_t=1-\frac{16t}{24+9t+t^2},\qquad
 \boxed{\quad R_I\le c_t^{(d-|I|)/4}.\quad}                    \tag{4}
\]

Here \(0<c_t<1\) throughout the stated mass interval. No claim for periods one, two, or three is made by this local-stencil constant.

For completeness, let \(P_\mu^\pm=(I\pm\gamma_\mu)/2\) and
\(V_\mu=P_\mu^-T_\mu+P_\mu^+T_\mu^\dagger\), where the \(T_\mu\) are the original spin-independent adjoint covariant shifts, including the thermal seam. Each \(V_\mu\) is unitary and

\[
 D_0=4I-\sum_\mu V_\mu,\qquad
 W=4I-\tfrac12\sum_\mu(T_\mu+T_\mu^\dagger).
\]

There are no closed paths of odd length at most three and no winding paths of length at most three on this domain. Two-step immediate reversals in \((\sum V_\mu)^2\) vanish because \(P_\mu^-P_\mu^+=0\). In the original canonical site-spin-color basis this yields

\[
 W_{aa}=4,\qquad (G_+)_{aa}=C_t:=(4+t)^2+4,
 \qquad (G_+)_{ba}=2(4+t)W_{ba}\quad(a\ne b,\ W_{ab}\ne0),
 \qquad \sum_{b\ne a}|W_{ab}|^2=2.                            \tag{5}
\]

For \(j=|J|>0\), set \(L_J=\sum_{a\ne b\in J}|W_{ab}|^2\le2j\). Thus

\[
 \operatorname{Tr}W_J=4j,\qquad
 \operatorname{Tr}(W_JG_{+,J})
  =4jC_t+2(4+t)L_J\le j(96+36t+4t^2).                        \tag{6}
\]

All omitted off-diagonal summands in this calculation are nonnegative squared transport entries, so the inequality applies to arbitrary spin/color source deletions, not just complete sites. Weighted Hilbert–Schmidt Cauchy–Schwarz gives

\[
 \operatorname{Tr}(W_JG_{+,J}^{-1})
 \ge\frac{(\operatorname{Tr}W_J)^2}{\operatorname{Tr}(W_JG_{+,J})}
 \ge\frac{4j}{24+9t+t^2}.                                    \tag{7}
\]

For \(E_J=4tG_{+,J}^{-1/2}W_JG_{+,J}^{-1/2}\), equation (1) gives \(0\preceq E_J\preceq I\). The arithmetic–geometric mean of the nonnegative eigenvalues of \(I-E_J\) now gives

\[
 R_I^4=\det(I-E_J)
 \le\left(1-\frac{\operatorname{Tr}E_J}{j}\right)^j
 \le c_t^j.
\]

This also holds when one eigenvalue is zero, and proves (4). Keeping \(L_J\) in (6) instead of replacing it by \(2j\) can improve the displayed constant for an individual complement. Equations (2)–(3) keep the exact weight and are preferable for a sharp joint expectation.

At vacuum degree (4) specializes to

\[
 |p_-|\le c_t^{3V}p_+,
 \qquad \log c_t^{3V}=-2Vt+O(Vt^2).                           \tag{8}
\]

It suppresses positive and negative fields alike. In particular it cannot on its own turn a sign event into a small probability.

## 4. Same-radius physical integral and the separate missing quantities

Fix the **already required** canonical radius \(r\), in particular \(r=1/2\) in the unblocked radius-two convention. Define

\[
 \mathcal E_r(U)=\max_{I\,\mathrm{even}} r^{|I|}
       [\det(Q_+)_{I,I}]^{1/4}R_I,
 \qquad M_r(U)=\max_I r^{|I|}|p_I(-t,U)|.                     \tag{9}
\]

In (9), `even` means every even subset of all \(d\) original coordinates. Then \(M_r\le p_+\mathcal E_r\) and \(\mathcal E_r\ge R_\varnothing\). No radius is reduced to make a bound pass. Let \(w(U)dU\) be the original nonnegative bare gauge weight, unchanged between \(\pm t\), and

\[
 d\mu_+=\frac{w p_+dU}{Z_+},\quad d_t=Z_-/Z_+,
 \quad a=\mathbb E_+R_\varnothing,
 \quad b=2\mathbb E_+[R_\varnothing;\ p_-<0].
\]

The exact identities are \(d_t=a-b\) and

\[
 \frac{Z_M}{Z_-}\le\frac{\mathbb E_+\mathcal E_r}{a-b}.
                                                                    \tag{10}
\]

The same-radius excess is bounded by
\(s\le\mathbb E_+(\mathcal E_r-R_\varnothing)\), whereas the negative-sector term remains the separate \(b\). Certified \(a\ge a_0>b_0\ge b\) and \(s\le s_0\) therefore enter #246's unchanged inequality

\[
 Z_M/Z_-\le1+\frac{s_0+b_0}{a_0-b_0}.                         \tag{11}
\]

For the actual physical source/contact dictionary \(q_K=\sum_I T_{KI}p_I\), an even more direct supplier at the specified output radius \(\rho\) is

\[
 \mathcal E_{T,\rho}
   =\max_K\rho^{|K|}\sum_I|T_{KI}|
          [\det(Q_+)_{I,I}]^{1/4}R_I.
\]

Then \(\max_K\rho^{|K|}|q_K|\le p_+\mathcal E_{T,\rho}\). Every literal source row, physical rescaling, repeated insertion and contact belongs in \(T\), and the entire expression remains inside the same \(\mu_+\) expectation. A bound on canonical coefficients does not certify the full dictionary automatically.

The inherited physical transfer comparison gives \(d_t\ge r_t^{6V}\), \(r_t=(1-t)/(1+t)\). Together with (8) this gives the following finite-regulator corollaries

\[
 \frac{Z_{\rm abs}(-t)}{Z(-t)}\le\frac{c_t^{3V}}{r_t^{6V}},
 \qquad
 \frac{\int w(-p_-)_+}{Z(-t)}
   \le\frac12\left(\frac{c_t^{3V}}{r_t^{6V}}-1\right).       \tag{12}
\]

This attenuation is uniform over all compact fields. The predecessor `c14_high_product_short_walk.md` and its independent audit already obtain extensive attenuation of the unblocked high determinant from the same short-walk moments; the vacuum rate of order \(2Vt\) is not new here. The extension to arbitrary canonical source complements, retaining their exact reflection determinants, is the new step. The combined exponent is still \(10Vt+O(Vt^2)\). Thus (12) does **not** provide a thermodynamic bound when \(t\asymp g^2\asymp1/\log N\); the same-law cancellation in (10)–(11) still has to be proved. The fixed-depth pinned conditional scalar root in #246 is not the unconditioned physical root, and this physical transfer comparison is not applied to its conditional internal matrix without a separate matching theorem.

## 5. Predecessors, checks, and scope

The existing `n1/research/shaoyang-verified-evidence-20261126/C14/` notes already prove vacuum mass reflection, finite transfer bounds, real-crossing suppression, a low-four spectral criterion, and deterministic high-product attenuation. In particular `c14_high_product_short_walk.md` and `c14_high_product_short_walk_independent_audit.md` supply the short-walk trace moments and the earlier extensive rate; they are credited rather than re-claimed. The new content here is the complementary-coordinate Gram estimate with its retained reflection determinant, and the explicit original-stencil attenuation for every source degree. The integral criteria are conditional suppliers, not a computed physical ensemble average.

`verify_source_gram.py` independently evaluates exact Pfaffian minors and exact Gram determinants on rational nonnormal charge-compatible matrices, including a negative vacuum and a singular vacuum with full saturation. It also checks the literal four-dimensional Wilson local stencil identities on nontrivial rational compact links. These are finite exact checks of the displayed algebra, not a thermal gauge integral, a cutoff theorem, a physical mass-root certificate, or a score change.
