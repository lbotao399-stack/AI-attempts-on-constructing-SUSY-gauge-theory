# Adding a superpotential to the stabilizer construction

The [large-orbit reduction](higgs_reduction.md) allows both Higgs masses and holomorphic masses growing with the same background. Here is a class in which one can do the two eliminations together, including their absolute constants. A useful application is the commutator superpotential of three adjoints.

## 1. Data and result

Use Reduction (1)–(3) with the same $w\ne0$ in the real representation. In the notation there let
$$
   \mathcal W(\phi)=\mathcal W_3(\phi)
                       +\tfrac12\phi^T m\phi+\ell^T\phi ,
   \qquad \mathcal W_3'(w)=0,\qquad mw=0,                           \tag{1}
$$
where $\mathcal W$ is invariant, $\mathcal W_3$ is homogeneous cubic, $m=m^T$ and derivatives use bilinear coordinates. A constant can be omitted. Put $A=\mathcal W_3''(w)$. This symmetric matrix kills $T_{\mathbb C}$ by differentiating equivariance of the gradient at its zero. It commutes with the stabilizer $H$. Assume
$$
        \ker A=(T\oplus K)_{\mathbb C},\qquad
                       W'=K\oplus B,\qquad j=\dim_{\mathbb R}B      \tag{2}
$$
for **real** orthogonal $H$ submodules $K,B$. In particular $A_B=A|_{B_{\mathbb C}}$ is invertible with image $B_{\mathbb C}$. The real-kernel hypothesis holds if the tensor of $\mathcal W_3$ is real up to an overall complex coefficient in these frames. An arbitrary complex kernel would require additional attention to the real spinor coordinates.

Add the ordinary positive scalar potential $\|\mathcal W'(\phi)\|^2$ to the action. Include the lower-right entry $\mathcal W''(\phi)/2$ in $M(\phi)$ of Reduction (3), **also inside its filter**. Use the full matrix spectral function even when it mixes the gluino and matter coordinates. The triangular change to $L_B$ at fixed $\chi$ still has determinant one. In this note the subscript on $L_B$ denotes that filter, and $B$ by itself denotes the heavy module of (2).

**Theorem.** The reduced theory is the $H$ theory on $K$ with
$$
              \mathcal W_{\rm light}=\mathcal W|_{K_{\mathbb C}} .
$$
Its vertex uses the ordinary independent algebraic spinor as in Regulator. In [Reduction (5)](higgs_reduction.md) replace the per-site constant by
$$
                              C_{G,H}\,4^{-j}.                       \tag{3}
$$
This holds for the signed and absolute empty integrals and for the undivided light marginals. The [moving-frame BV pushforward](higgs_reduction_bv.md) holds with the same replacement and the superpotential term in the light spinor shift. At fixed cutoff the light coefficients have error $O(R^{-1})$ in the indicated weighted integral norms with fixed light derivatives.

For the **original** summed vertex the limiting light integral acquires, in addition to Reduction (11), the factor
$$
                        \operatorname{Pf}\big(C(1-D_B(h))\big) .      \tag{4}
$$
Thus if the new heavy multiplets include charged colors their complementary operators must also be counted.

## 2. Scalar calculation

In the moving frame write
$$
                  \Phi=R w+u+c/R+i b/R,\qquad
        u\in K_{\mathbb C},\quad c\in B_{\mathbb C},\quad b\in T .
$$
The new scalar volume relative to the light variables contains $\pi^{-j}R^{-2j}\,d^{2j}c$. The scalar hopping and moment equations at leading order are those of Reduction with $u\in K_{\mathbb C}$. In particular there is no linear moment on $B_{\mathbb C}$ at $w$. The superpotential gives
$$
 \begin{aligned}
   \mathcal W'(R w+u)&=\mathcal W'(u),\\
   \mathcal W'(\Phi)&= A_B c+\mathcal W'(u)
                                      +O(R^{-1}\operatorname{poly}(u,b,c)).
 \end{aligned}                                                     \tag{5}
$$
The $T$ component of $\mathcal W'(u)$ is zero. Indeed for $X\in\mathfrak g$ apply invariance to $\mathcal W'(R w+u)^T X(R w+u)$, identically zero as a polynomial in $R$. Its linear coefficient is $\mathcal W'(u)^T Xw$. The $K$ projection of the gradient is the gradient of the restriction. Hence the $c$ integration is an independent shifted complex Gaussian after using the coordinate
$$
                   F_B=A_B c+\operatorname{pr}_B\mathcal W'(u)
$$
and gives $|\det A_B|^{-2}$ with the normalized measure and the $R^{-2j}$ power kept separately.

For the tails use $\delta=\Phi-R w$. On the whole tube the exact identity is $\mathcal W'(\Phi)=A_B c+\mathcal W'(\delta)$. Thus $\|c\|\le C(1+\|\mathcal W'(\Phi)\|+\|\delta\|^2)$. Together with the pin and the bounds of Reduction section 5 this gives at least exponential tails in $\|c\|$ along with the earlier bounds. The smooth local comparisons in that proof continue to hold by (5). The moment equation in $\mathfrak h$ now includes the $B$ moment of $c/R$, which is $O(R^{-2}\|c\|^2)$ because $K,B$ are orthogonal invariant real summands.

## 3. Heavy spinors, sources and the factor four

The leading part of $M(\Phi)/R$ splits into the old off-diagonal mass on $\mathfrak m\oplus T$ and $A_B/2$ on $B$. On the complement it vanishes. The same contour argument gives the limit $\operatorname{pr}_{\mathfrak h\oplus K}$ of the filter, to the same accuracy. The basis projections here are real and shared between the two chiralities. Change to $L_B,\chi$. Scale the $\mathfrak m$ gluino columns of $L_B$ by $R^{-1}$ as before, the $B$ matter columns of $L_B$ by $R^{-1/2}$, and keep $l$ on $T$ unscaled. The additional Berezinian per site is $R^{2j}$.

The $\mathfrak m$ gluino still exhausts every $l$ in the integral for light observables. Finite terms involving $l$ from $\mathcal W''(u)$ then vanish, even terms connecting $T$ to $K$. In the new heavy block, with rescaled column $\zeta$, the surviving exponent is
$$
          \tfrac14\zeta^T C
                      (P_+ A_B+P_-\overline{A_B})\zeta .
$$
Its paired Pfaffian, including the two conjugate chiralities with the even-volume sign, gives $|\det(A_B/2)|^2$ per site. The independent algebraic columns in the heavy sectors integrate to one. Multiplying with the $c$ integral gives
$$
             R^{2j}|\det(A_B/2)|^2\,R^{-2j}|\det A_B|^{-2}
                                       =4^{-j}.
$$
In particular dropping the $1/2$ in the mass matrix, as distinguished from the common $1/2$ in a skew exponent, would change the answer. The surviving light Yukawa and Hessian are the restriction to $K$. If the original filter is the identity the large $B$ mass still saturates its $L$ coordinates but leaves $C(D_B-1)$ on the original heavy spinor, giving (4).

The full joint polynomial in the rescaled variables can have $R^{-1/2}$ terms. Each such term from the rescaled column is odd in $\zeta$ at this order. It vanishes after integration against the even leading $\zeta$ exponential. More generally the substitution $\zeta\mapsto-\zeta$ removes all odd powers of its scale factor. The reduced error is therefore $O(R^{-1})$, also with light derivatives and after insertion of the light source exponential. The absolute-value claim uses the estimate after the full spin integration.

In [Higgs BV section 4](higgs_reduction_bv.md) the extra light variation is the $K$ projection of the conjugate gradient in (5), precisely the $e_\sigma z_\sigma$ term of [Matter BV (2)](matter_bv.md). The large $A_B c$ shift has zero projection there. The ghost coordinates in Higgs BV use the variation of the **scalar**, which has no new superpotential term. In particular its annihilation by $M_\psi$ and the adapted-coordinate proof of the chain identity are unchanged. The source polynomial in principal spinors is still evaluated after light antifields have been specified. This proves the source assertion with (3).

## 4. Three adjoints

Take $W=\mathfrak g^3$ with invariant real inner product and
$$
       \mathcal W_3=\lambda\,\langle\phi_1,[\phi_2,\phi_3]\rangle,
                       \qquad w=(v,0,0),\qquad\lambda\ne0 .
$$
Here the pairing is complex bilinear after extension. Let $H=Z_G(v)$ be the actual stabilizer with Lie algebra $\mathfrak h$ and complement $\mathfrak m$. The orbit tangent is the first $\mathfrak m$. The Hessian pairs the second and third copies by $\pm\lambda\operatorname{ad}v$, a symmetric full matrix since the adjoint operator is skew. Its kernel on either of these copies is $\mathfrak h$. Hence
$$
       K=\mathfrak h^3,\qquad B=\mathfrak m\oplus\mathfrak m,\qquad
                       j=2k .
$$
The light cubic is exactly the same commutator expression on $\mathfrak h$. With the original Yukawa, the extra weight is the **fourth** power of the complementary $\mathfrak m$ Pfaffian, two from the gauge breaking and two from the Hessian. With the filtered choice it is absent. This includes singular Cartan elements that leave several simple factors. The residual action has the inherited couplings. The stabilizer construction does not by itself tune several simple factors along a prescribed interacting trajectory.

For regular $v$ of a connected group the residual gauge group is the maximal torus, the light cubic vanishes and the three adjoints are all neutral. The bosons and spinors in the light four-dimensional limit can be obtained by [Residual limits section 2](higgs_reduction_limits.md). At each fixed nonzero $g_N$ one may take $\lambda_N\ne0$ proportional to $g_N$ before selecting $R_N$. This order keeps the Hessian invertible on $B$ at the first limit. With the original vertex, (2) there with the doubled complementary exponent gives the same uniform empty-weight estimates and the same light limit. Only light fields are asserted in this comparison.

Thus there are four massless Weyl fields, three complex scalars and one Maxwell field per Cartan generator. For a single adjoint without the cubic there are two Weyl fields and one complex scalar with the Maxwell field. These are the free field contents of the extended multiplets. The finite table used so far has **one** supersymmetry ghost. Extended free charges require the additional construction in [Extended abelian multiplets](extended_abelian.md).
