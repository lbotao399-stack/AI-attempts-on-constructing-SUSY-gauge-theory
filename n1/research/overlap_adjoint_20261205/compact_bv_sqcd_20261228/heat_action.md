# An exactly reflected finite-heat regulator for matter

This note defines a **different bare action** using the heat ket of [Plane](../overlap_gram_plane_dec25.md) for each real fermion representation. At finite heat length the action has a sign-function approximation and a heavy determinant. Both factors are specified below. The companion [positivity proof](heat_positive.md) gives reflection positivity and a strictly positive partition function at arbitrary finite coupling with a confining scalar potential. We do not import these conclusions for the original half-overlap at the same gauge weight.

## 1. Four-dimensional definition

Use the groups, real color representations, plaquettes, chiral scalar fields, and Berezin orientation of [Regulator](regulator.md). On the gauge plaquettes one may use any of its nonnegative positive-type central weights positive near identity, or [Component sum (3)](component_sum.md). Take an even rectangular lattice, periodic gauge and scalar fields and the four AP spin signs. For each real spin-color block $b$ let $H_b$ be the Hermitian Wilson kernel with the very same mass parameter as in Regulator. Pick a finite $u_b\ge0$ per invariant block. For notational simplicity write $u,H$ for the corresponding block-diagonal matrices, with $u$ scalar on each block. Set
$$
 \begin{split}
    S_u&=\tanh(u H),\qquad D_u=\tfrac12(1+\Gamma S_u),\\
    \mathcal C_u(U)&=\det(2\cosh(u H))^{1/2}
           =\prod_{\text{quaternionic lines }i}2\cosh(u_i h_i).
 \end{split}                                                       \tag{1}
$$
Here $h_i$ is the Hermitian Wilson eigenvalue, once per pair. The square root is positive. In the original integral replace $D$ by $D_u$ in the unsummed fermion term and multiply the gauge weight by $\mathcal C_u$. Keep the independent Grassmann auxiliaries, with their original sign and coefficients. Take one onsite Yukawa exponential
$$
      \mathcal Y=\frac12\sum_x L_x^T C
                   (P_+\mathcal M_x+P_-\overline{\mathcal M_x}) L_x ,
       \qquad \mathcal M_x^T=\mathcal M_x .                          \tag{2}
$$
The site index on $\mathcal M$ means evaluation of the **same** equivariant polynomial in $\phi_x,\bar\phi_x$ at each site. For SQCD in Regulator (8),
$$
             \mathcal M=
                 \begin{pmatrix}0 & y_+Y^+\\
                           y_+(Y^+)^T & \mathcal W''(\phi)/2
                 \end{pmatrix}.                                    \tag{3}
$$
This also allows an onsite mass of the same reality type. A filter of the Yukawa fields reaching across the cut is outside this proof. Use the original covariant nearest-neighbor scalar kinetic action and a real, gauge-invariant onsite potential $V_s$ with
$$
       \int (1+\|\phi\|)^p e^{-V_s(\phi)}\,d^{2n}\phi<\infty
                    \qquad\text{for every fixed }p.                 \tag{4}
$$
Only finitely many such moments are needed for a prescribed finite list. Examples include (7) of Regulator at $t>0$, and the **unfiltered** prescription of [Stability](sqcd_stability.md) for $g>0$ with no neutral summands, where the positive quartic controls the negative bare mass. In the latter case the matching coefficients are a useful choice of confining polynomial. At finite $u$ the matching calculation itself changes. The massless bare action with unbounded flat directions requires a separate integrability argument.

These prescriptions make the model finite. All boson and auxiliary contact insertions of polynomial growth are defined coefficientwise. One can use any compact Lie group, including components acting orthogonally with negative determinant. Quaternionic reality of $H$ follows from real color hops. The skew and conjugation relations for $CD_u$ are the ones in Regulator section 2 since $\tanh$ is real on the spectrum and odd. At finite $u$ the lowest singular value of $D_u$ is bounded below by $\frac12(1-\tanh\|uH\|)>0$. The full skew matrix with (2) can still be singular. This action extends off the admissible set even if $H$ has a zero eigenvalue.

## 2. Exact polynomial identity with the heat ket

To distinguish the algebraic Grassmann variable from a Fock operator, write $\chi$ for the former, with $L=\eta+\chi$, and
$$
     X=P_+J a^\dagger+P_-a,\quad
     \mathcal P=\exp\!\left((a^\dagger)^T J a^\dagger/2\right)|0\rangle .
$$
Use the paired frames, $\Omega_+$ and $C=-J\Gamma$ of [Local mass norm](local_mass_norm.md). For any polynomial $P$ in $L$, including $\exp\mathcal Y$ and its product with marked words, in **field order**
$$
 \boxed{\displaystyle
  \mathcal C_u\int d\eta\,d\chi\,
          \exp\!\left(\eta^T CD_u\eta/2-\chi^T C\chi/2\right)P(L)
       =\left\langle\Omega_+,P(i X)\bigwedge(e^{uH})\mathcal P\right\rangle .}
                                                                    \tag{5}
$$
One may collect all the real blocks in a common order. Both sides are polynomial in every external odd source. A fixed overall sign from the four-component orientation is one on the even lattices used here. When working with partial open boxes below we define the right side directly, using paired orientation on all subspaces.

To prove (5) let $P_i$ be rank-two orthogonal quaternionic line projections diagonalizing the Hermitian Wilson blocks. In the free Gaussian on the left replace $D_u$ by
$$
         D(p)=P_+\Pi(p)+P_-(1-\Pi(p)),\qquad
                        \Pi(p)=\sum_i p_i P_i .
$$
Here the product is in the indicated order. The coefficient of $p_i$ in the skew matrix is $C\Gamma P_i=-J P_i$ of rank two. Its exterior quadratic form squares to zero. Hence the **entire** integrated polynomial is separately affine in every $p_i$, even with insertions. At all vertices $p_i=0,1$ the projection identity of [Start (2)](simple_start.md) and the auxiliary contact cancellation give exactly $\langle\Omega_+,P(i X)\Psi_{\Pi(p)}\rangle$. The proof uses the paired two-projections decomposition, so applies to every such projection without transversality. On the other hand the heat ket, in a common oriented quaternionic eigenframe, equals
$$
                 \bigotimes_i (|0\rangle_i+e^{2u_i h_i}|12\rangle_i).
$$
The frame can be changed inside each eigenspace since the onsite symplectic tensor and the paired volumes are invariant. Divide by $\mathcal C_u$. The product of the $e^{u_i h_i}$ is one because $\operatorname{Tr}(uH)=0$ by the spin trace. The resulting weights are independent Bernoulli probabilities with
$$
                 p_i=\frac{e^{2u_i h_i}}{1+e^{2u_i h_i}}
                         =\tfrac12(1+\tanh(u_i h_i)).
$$
The average of a separately affine function is its value at these probabilities. This proves (5) also in degenerate spectral spaces, with the positive normalization fixed. For example, at $u=0$ the two contributions $D_0=1/2$ and $\mathcal C_0=2^{\dim_{\mathbb C}H/2}$ give empty value one.

**Independent markings.** To permit unsummed fields first use $\eta=L-\chi$ and mark $L,\chi$ with independent odd columns $j,k$ in source order. Write $A_\chi=-C$. Relative to the $L$ generating polynomial the extra factor from the $\chi$ integral is
$$
       \exp\!\left[\tfrac12(j+k)^TA_\chi^{-1}(j+k)
                               -\tfrac12j^TA_\chi^{-1}j\right].     \tag{6}
$$
This formula uses the positive Grassmann exponent and sources $j^T L+k^T\chi$. Apply all coefficient extractions, including for the Yukawa exponential, to the **product** in (6), with the field-order permutation. This keeps the contacts of an auxiliary marking with an interaction on the same site. The matrix in (6) has no intersite entries. Its kernels are preserved under the reversing spin reflection since $(C\gamma_4)^T C(C\gamma_4)=-C$ in Plane (3), with the other minus from reversing the order. Thus source reduction on words in opposite open halves factors and intertwines reflection. Equation (5) on the $L$ algebra is often sufficient.

## 3. Three finite identities for the defect

At every finite $u$ one has
$$
 \begin{split}
    \Gamma D_u+D_u\Gamma-2D_u\Gamma D_u
         &=\tfrac12\Gamma\,\operatorname{sech}^2(uH),\\
    \nu_{b,u}=\operatorname{Tr}_b\Gamma(1-D_u)
         &=-\tfrac12\operatorname{Tr}_b\tanh(u_b H_b),\\
    d\log\mathcal C_u
         &=\tfrac12\operatorname{Tr}\big(u\tanh(uH)\,dH\big).
 \end{split}                                                       \tag{7}
$$
These follow by multiplication and the trace derivative of a matrix function, including at repeated eigenvalues. The second number need not be integral. Use the axial variation (9) of Regulator with $D_u$ and charges $q_b$ leaving (2) and the scalar action invariant. It still acts by $i q_b\Gamma$ on $L_b$. Varying the free exponent, the mixed $\eta,\chi$ terms cancel as before. The remaining exponent variation is
$$
        E_u=\frac{i}{4}\sum_b q_b\,
                     \eta_b^TC\Gamma\operatorname{sech}^2(u_b H_b)\eta_b .
                                                                    \tag{8}
$$
Indeed the symmetric variation inside the two odd fields gives $i q_b C[(1-D_u)\Gamma D_u+D_u\Gamma(1-D_u)]$ as the change of their skew matrix. The infinitesimal Ward identity at fixed links with the scalar variables integrated is therefore
$$
     \mathcal I_{U,u}(\delta P)
          =i\sum_b q_b\nu_{b,u}\,\mathcal I_{U,u}(P)
                            -\mathcal I_{U,u}(E_u P) .               \tag{9}
$$
Use invariant scalar integration or the change of variables on a scalar cutoff followed by (4). The scalar and heavy Jacobians for this rotation are one. An anomaly-free trace relation of the exact overlap need not cancel the finite-$u$ expression without the insertion in (8).

For the rigid ghosts use the field and antifield tensors of [Matter BV](matter_bv.md) unchanged. In particular keep the commuting spinor $z$, the odd translations $\tau$, their ghost law and the AP seam. Let $\rho_u^0$ denote the new microscopic weight with $D_u$ and **without** $\mathcal C_u$. Put $H_{\rm BV}=H_1+H_2$ for the same generator as there, and $s$ for its field vector in $H_1$. On the original compact chart and across a zero of the cutoff,
$$
 \begin{split}
 e^{-H_{\rm BV}}\Delta(\mathcal C_u\rho_u^0 e^{H_{\rm BV}})
    &=\mathcal C_u e^{-H_{\rm BV}}\Delta(\rho_u^0 e^{H_{\rm BV}})\\
    &\quad+\tfrac12\mathcal C_u\rho_u^0\,
                          \operatorname{Tr}(u\tanh(uH)\,sH).
 \end{split}                                                       \tag{10}
$$
This is the BV product rule. The quadratic antifields involve only fermion slots, and the heavy factor depends only on the links. The first term has all the original bracket and Euler slots with the new density. In particular the derivative of $D_u$ is included. The gauge part of the new trace vanishes by covariance. The $Q_z$ and translation parts must be kept. The same formula works in a local profile. The identity $\Delta^2=0$ supplies the consistency relation, without setting the defect to zero.

## 4. What the approximation controls

Assume again the Regulator gap $|H_b|\ge\delta>0$. For each block of dimension $d_b$ on the whole lattice,
$$
 \begin{split}
 \|D_{b,u}-D_b\|&\le e^{-2u_b\delta},&
 |\nu_{b,u}-\nu_b|&\le d_b e^{-2u_b\delta},&
 \|\operatorname{sech}^2(u_bH_b)\|&\le4 e^{-2u_b\delta},\\
 0&\le\log\mathcal C_u-\tfrac12\operatorname{Tr}(u|H|)
                      \le \tfrac12\sum_b d_b e^{-2u_b\delta}.
 \end{split}                                                       \tag{11}
$$
The coefficient vector of (5) on the entire exterior algebra in the centered variables, divided by $\mathcal C_u$ and **before** multiplying by (2), differs in Euclidean norm from the physical one by at most $\sqrt2\sum_b(d_b/2)e^{-2u_b\delta}$. Indeed every vertex of the Bernoulli average gives an orthonormal paired ket in the chosen eigenbasis. The probability of any different occupation is bounded by the sum of wrong-pair probabilities. Use the isometry of the coefficient map of Start (2). In particular the estimate is absolute on all ranks. For a fixed volume the corresponding inserted error after a polynomial interaction follows by a finite sum of coefficients with polynomial scalar bounds and (4).

The kernel estimates have local versions. For fixed $0<\delta'<\delta$ and a uniform norm bound on $H$, take contours a positive distance from the two spectral intervals in the half-planes $\pm\operatorname{Re} z\ge\delta'$. There $\tanh(uz)-\operatorname{sign}(\operatorname{Re} z)$ and $\operatorname{sech}^2(uz)$ cost $C e^{-2u\delta'}$ for $u\ge1$. The function $\log(1+e^{\mp 2u z})$ on the two contours has the same bound. Use the resolvent formula and insert differentiated hops in all ordered positions. For a resolvent on such a contour, conjugation by $\exp(c\,\mathrm{dist}(x,x_0))$ changes $H$ in operator norm by $O(c)$ by the bounded row and column sums of the nearest-neighbor hops. Small fixed $c$ preserves half the contour distance. Thus each matrix entry has exponential decay in the separation. A fixed ordered derivative has the corresponding product of decays joining the endpoints through its link insertions. Derivatives of a hop at the same link have fixed bounds. This proves the same local exponential estimate with the factor $C_k e^{-2u\delta'}$ for the three error functions, including the log after removal of $u|H|$. The removed term has the same spatial locality with cost $C_k u$, using the functions $\pm uz$. For a traced derivative sum the closed paths with the first link held fixed, using a fraction of their exponential rate to sum the base site.

In particular, taking $u$ large makes the *spin sign* and the finite chiral breaking very accurate in these norms. It can produce a gauge reweighting of order $u$ **per site**. Division by $\mathcal C_u$ at each fixed link would remove the factor required in the proof of reflection positivity. The large-$u$ limit, a volume limit and matching the gauge coupling require further arguments. An error estimate before multiplying the Yukawa exponential cannot alone justify passing through a growing number of scalar integrations or a small denominator. See [the heat checks](check_heat_action.py).
