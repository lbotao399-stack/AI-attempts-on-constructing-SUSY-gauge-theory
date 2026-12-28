# The centered BV equation with a ternary contact

The physical exterior calculation uses centered slots. Their ordinary product is sensitive to the removal of the local Gaussian contact. We derive the BV operator on **that product** and the actual generating function after eliminating the independent algebraic spinors. In particular the double deletion in a gauge equation is the highest-order part of a nilpotent differential operator. The lift of the global SUSY ghost acquires a quadratic term even in the absence of a superpotential.

## 1. Data

Use the finite pure or vectorlike weight of [Regulator](regulator.md), including the four antiperiodic cuts, the link Haar factors, the actual Wilson and collar weight, the scalar action and all the kinetic half-overlap blocks. No step of the interacting estimates is needed. The algebra works in a smooth link chart or a Haar frame and is polynomial in the odd fields. Extend by formal ghost and source order. Integrate only with the convergence conditions of Regulator, or take the following identities before integration of the even fields.

Write $\eta$ for the principal odd variables, including gluino and quarks, $\chi$ for their independent algebraic spinors (called $X_\eta$ in Regulator), $L=\eta+\chi$, and $X$ for the centered operators in the **source** convention of [Local mass](local_mass_norm.md). We work in the exterior symbol algebra on $X$. The free and interacting factors of the weight are
$$
       W_0\,e^{\eta^T C D\eta/2}\,
            e^{-\chi^T C\chi/2}\, e^{Y(L)},\qquad
       W_0=W_g e^{-S_s}.                                            \tag{1}
$$
Here $C,D$ denote the corresponding direct sums, with $C$ constant, and $Y$ is quadratic in $L$, including the unfiltered Yukawa and superpotential Hessian. The same calculation works for a gauge-dependent linear filter on $L$ in $Y$. For the pure theory use $Y=0$, adjoining an independent normalized $\chi$ if it was absent. Use the ghost, link and matter antifields of [BV](bv.md) and [Matter BV](matter_bv.md), with left derivatives. We include the $\chi$ antifields before the elimination. The ghosts are the odd site field $c$, the even global spinor $z$ with its cut lift, and odd translations $\tau$, with their dual sources. The formula also applies to [profile ghosts](profiles_bv.md) in the specified finite lift.

We first calculate with $W_0>0$. The weighted meaning and extension at zeros are given below. Let $\Delta$ be the divergence (1) of BV with the reference coordinate or Haar density. Denote by $\Delta_{\rm full}$ the version with $\chi$ included.

## 2. A finite intertwiner

Use the canonical substitution $\eta=iX$, $\eta^*=-i p$, so $p$ is the even source dual to $X$ and the fermion term of $\Delta$ becomes $-\partial_{X_i}\partial_{p_i}$. Write $\partial_i=\partial^L_{X_i}$ and put
$$
        T=\exp\left(-\tfrac12(C^{-1})_{ij}\partial_i\partial_j\right),
        \qquad \Theta_i=T X_i T^{-1}=X_i+(C^{-1})_{ij}\partial_j .    \tag{2}
$$
An $X_i$ in an operator denotes left multiplication. The commutator with the exponent in (2) gives the displayed derivative, with zero next commutator. In particular $\Theta_i\Theta_j=-\Theta_j\Theta_i$. On two slots $T(X_i X_j)=X_i X_j+(C^{-1})_{ij}$. Define
$$
   \mathcal P F =
       T\left[\frac{\int d\chi\,e^{-\chi^TC\chi/2}
                      F(\eta,\eta^*,\chi,0,\ldots)}
                         {\operatorname{Pf}(-C)}\right]_
                                    {\eta=iX,\ \eta^*=-i p}.        \tag{3}
$$
This map keeps the order of all external sources. Direct Gaussian contraction of $\chi$ gives $T^{-1}$ on a polynomial in $L$ after the indicated substitution. For example $\langle\chi_i\chi_j\rangle=(C^{-1})_{ij}$ cancels the $-C^{-1}_{ij}$ of $T(iX_i iX_j)$. By the same contraction on all pairs,
$$
 \mathcal P F(L,\eta^*,\ldots)=F(iX,-ip,\ldots),\qquad
 \mathcal P(\eta_i F)=i\Theta_i\mathcal P F .                         \tag{4}
$$
The first identity uses $\chi^*=0$ and no separate $\eta$ dependence in $F$ except its antifield. The second requires no such restriction on $F$.

The empty-bra expectation of $\mathcal P F$ in the kinetic occupied state gives exactly the original integral of $F$ with the two Gaussian factors in (1), with $\chi^*=0$ and the indicated dual source conversion. This is the ordered all-rank identity [Words (2)–(3)](../overlap_occupied_words_dec24.md) after taking out the $\chi$ integration. In particular $\mathcal P$ is not an instruction to remove the color-dependent vacuum factor. It is also not a product homomorphism on uncentered observables.

Write $\rho_0=W_0 e^{\eta^T C D\eta/2-\chi^T C\chi/2}$ and let $\delta_0$ be the operator on the centered variables specified by
$$
 \delta_0=T\left[
  (W_0 e^{-X^TCDX/2})^{-1}\Delta(W_0 e^{-X^TCDX/2}\,\cdot\,)
                                              \right]T^{-1}.
$$
Then
$$
        \delta_0^2=0,\qquad
        \delta_0\mathcal P F
                   =\mathcal P\{\rho_0^{-1}\Delta_{\rm full}(\rho_0 F)\}.
                                                                    \tag{5}
$$
Indeed the $\chi$ part on the right integrates to zero by exterior integration by parts, including when $\partial_{\chi^*}$ hits a nonzero term at $\chi^*=0$. All remaining derivatives pass through the normalized finite integral. Canonical substitution and conjugation give (5). There is no kinetic inverse in this operation.

## 3. The explicit operator

For each even link or scalar direction $a$ use a vector field $R_a$, Haar divergence zero on a link and a coordinate derivative for a scalar. Use one full link frame per bond. Write $[R_a,R_b]=f_{ab}^{\ \ c}R_c$ for the *actual* bracket on functions, $\xi_a$ for its odd dual source and $\Delta_{\rm gh}$ for the ghost part in BV (1). Define
$$
 \begin{aligned}
       L_i &= (DX)_i-[(1-D)C^{-1}]_{ij}\partial_j,\\
       L_a &= R_a+R_a\log W_0
                       -\tfrac12\Theta^T C(R_aD)\Theta,\\
       \delta_0&=(C L)_i\,\partial_{p_i}
          +\sum_a L_a\partial_{\xi_a}
          -\tfrac12 f_{ab}^{\ \ c}\xi_c\,\partial_{\xi_a}\partial_{\xi_b}
          +\Delta_{\rm gh}.                                       \tag{6}
 \end{aligned}
$$
The bracket term, acting on $\xi_a\xi_b$, gives $+f_{ab}^{\ \ c}\xi_c$, as required for the divergence of two vector fields. In a link chart include instead the reference density in the divergence. To derive (6), the odd term before $T$ is $(-\partial_i+(CDX)_i)\partial_{p_i}$. Equation (2) gives $C L$ in its place. The even derivative differentiates the logarithm of the kinetic exponential, then $X$ becomes $\Theta$. In particular for $\dot D=R_aD$ the ordered operator is
$$
 -\tfrac12\Theta^T C\dot D\Theta
    =-\tfrac12 X^TC\dot D X +\tfrac12\operatorname{Tr}\dot D
         -(\dot D X)_i\partial_i
         +\tfrac12(\dot DC^{-1})_{ij}\partial_i\partial_j .         \tag{7}
$$
Use $\{\partial_i,X_j\}=\delta_{ij}$, $\dot D^T C=C\dot D$ and $C^T=-C$. Thus the trace and the one-slot correction as well as the two-slot term are compulsory. In particular $\{L_i,L_j\}=0$, $[L_a,L_i]=0$ and $[L_a,L_b]=f_{ab}^{\ \ c}L_c$ by the same conjugation on the original commuting odd derivatives and even frame fields. These are identities of *operators*, including the terms in which the derivative of $D$ is itself differentiated.

For the interacting centered equation set $Y_c=Y(iX)$ and
$$
                 \delta=e^{-Y_c}\delta_0 e^{Y_c}.
$$
The exponential here and for the rest of this note is ordinary exterior multiplication. Equivalently shift each $\partial_i$ in the ordered formula by $\partial_i Y_c$ and each $R_a$ by $R_aY_c$, keeping the order, so a second derivative sees the first shift as well. This gives $\delta^2=0$, $\delta 1=0$. In the original centered variables the changes arise because $Y$ in (1) multiplies the centered slots. The pure formulas (2)–(3) of [Equations](simple_equations.md) are exactly the $\partial_p$ coefficient after multiplication by $C^{-1}$, and the appropriate normalized pair of link rows of (6), on one antifield.

The order of $\delta$ on the ordinary symbol algebra is at most **three**. Its principal third-order part is exactly
$$
           \frac12\sum_a\big((R_a D)C^{-1}\big)_{ij}
                                  \partial_i\partial_j\partial_{\xi_a}.
                                                                    \tag{8}
$$
Thus, for example, testing first on $\xi_a$, then $X_i,X_j$, the iterated graded commutator with the three multiplication operators, applied to one, is $-((R_aD)C^{-1})_{ij}$. It vanishes in directions invisible to $D$. When the overlap changes in a link direction this third-order tensor cannot be dropped while retaining the ordinary centered product. On the uncentered algebra the original operator is second order. This difference is the local contraction in (2).

## 4. The global ghosts after elimination

Use the on-shell lift $H=H_1+H_2$ in BV (6)–(7) and Matter BV section 4. A purely algebraic way to specify all the sources that enter the answer is
$$
   H\big|_{\chi^*=0,\ \eta^*=-ip}=H_0+\ell^T\eta,\qquad
   \ell_i=-\partial^L_{\eta_i} H\big|_{\chi^*=0,\ \eta^*=-ip}.
                                                                    \tag{9}
$$
Use $H_0$ at $\eta=0$. There is no $\chi$ left on this slice. Indeed the lift varies $\chi$ only in the omitted gauge antifield term. The tables are affine in the principal fermions. Thus $\ell$ is independent of them, odd, linear in the field antifields and linear in $c,z,\tau$. The sign in (9) puts the odd coefficient on the left. The quadratic source of the open square is included in $H_0$ with the conversion $-\tfrac12 p^T M_z p$.

For example, acting on a link in its dual frame, the rigid part of $\ell^T\eta$ has the terms
$$
 \sum_{x,\mu}\Big\langle U_{x,\mu}^*,
       \frac g2\left\{
           (z_x^TC\gamma_\mu\lambda_x)^a T_a U_{x,\mu}
          +U_{x,\mu}(z_{x+\mu}^TC\gamma_\mu\lambda_{x+\mu})^a T_a
             \right\}\Big\rangle
       +\sum_{x,\sigma} (u_\sigma^*)^T
                       b_\sigma z_x^TC P_\sigma\psi_x .
$$
In this display the Lie basis and $g$ are physical as in BV, $u_+=\phi,u_-=\bar\phi$ and $b_\sigma=-i\sigma\sqrt2$. The adjoint and quark variations independent of $\eta$ belong to $H_0$. The other linear terms are obtained by inserting the gauge and translation variations on the principal odd columns into $-\eta^*s\eta$. This specifies (9) without selecting a chirality or taking the ghosts anticommuting. The ghost-antifield term encoding $s\tau^\mu=2v^\mu$ is in $H_0$ as well. The two antiperiodic signs on a transported rigid bilinear multiply to one.

**Elimination formula.** Put $s=C^{-1}\ell$ (a shift, distinct here from a differential). Then
$$
 \begin{aligned}
       \mathcal P(e^{Y(L)+H})&=e^{Y_c+H_c},\\
       \boxed{\displaystyle
       H_c=H_0+i\ell^TX+\tfrac12\ell^TC^{-1}\ell
                      +Y(iX+s)-Y(iX) .}                            \tag{10}
 \end{aligned}
$$
To prove it, (4) gives $e^{H_0}e^{i\ell^T\Theta}e^{Y_c}$. Write the operator in the middle as the exponential of $A=i\ell^T X$ and $B=i\ell^TC^{-1}\partial$. Both are even and $[B,A]=\ell^TC^{-1}\ell$ is central with respect to them. Thus
$e^{A+B}=e^A e^B e^{[B,A]/2}$. The derivative translates $X$ by $-iC^{-1}\ell$, giving (10). In particular the $\ell^2$ term is **plus** in this convention. If $Y(L)=L^T K L/2$, $K^T=-K$, the last two terms involving $Y$ combine to
$$
                   s^T K iX+\tfrac12 s^T K s .
$$
All derivatives of the actual coefficient $K$, including link derivatives of a filter, remain in $\delta$ and in differentiating $H_c$. The linear shift is already required in the one-ghost Ward equation. The quadratic terms from $M_z$, the contact removal and $K$ have different origins. In particular adding just the original open-algebra Hessian to a replacement $\eta\mapsto iX$ would miss two terms in SQCD.

The expression $H_c$ is at most quadratic in antifields, including in interacting SQCD. It retains all orders in the generating exponential. For arbitrary inserted polynomials containing $L$ only, elimination in the presence of the lift replaces each $L$ by $iX+s$ in the ordered product, multiplying by $e^{Y_c+H_c}$. For a separate raw $\eta$ use $i\Theta$ **on that whole expression**. For a separate $\chi$ use $L-\eta$. These rules include independent ordered sources, also in the presence of off-shell fields after the Gaussian elimination of [Off shell (3)](off_shell.md). To eliminate the latter without order ambiguity, set their duals to zero and perform their Gaussian pushforward first. With insertions involving the duals differentiate the full weight before setting them to zero.

## 5. Weighted consistency and higher contacts

Let $\rho=\rho_0 e^{Y(L)}$. Equation (5) gives the precise transferred defect,
$$
 \begin{aligned}
        \mathscr D&=e^{-H_c}\delta e^{H_c},\qquad
        m_c=\mathscr D1,\\
        e^{Y_c+H_c} m_c
          &=\mathcal P\{\rho_0^{-1}\Delta_{\rm full}(\rho e^H)\}
            =\mathcal P\{\rho_0^{-1}e^H\mathscr M_\rho\},\\
        \mathscr D^2&=0,\qquad \mathscr D m_c=0 .                    \tag{11}
 \end{aligned}
$$
The transformed equation uses the **exponential with** the defect inside the pushforward. Simply applying (10) to the individual products of a master bracket as if $\mathcal P$ respected multiplication would be incorrect. The same formula with an inserted $F$ before differentiation follows from (5). For $z=\tau=0$ the right side vanishes by gauge invariance and the ghost divergence of BV (3), so the exact gauge master equation survives in the centered algebra. For nonzero rigid ghosts (11) transfers the full breaking. Nilpotence of $\mathscr D$ includes its multiplication term $m_c$ and is not a proof of exact rigid symmetry at finite cutoff.

Here is an equivalent formulation entirely on the ordinary centered product. For a homogeneous $A$ let $\mu_A$ be multiplication and define
$$
   l_n(A_1,\ldots,A_n)
          =[\cdots[\delta,\mu_{A_1}],\ldots,\mu_{A_n}]\,1
$$
with graded commutators. Then $l_0=0$, $l_1=\delta$, $l_n=0$ for $n>3$. In these unshifted parity conventions these operations are graded symmetric and odd. The master insertion is
$$
                 m_c=l_1(H_c)+\tfrac12 l_2(H_c,H_c)
                              +\tfrac16 l_3(H_c,H_c,H_c).          \tag{12}
$$
There can be no term of order above four in the field and ghost antifields or above four in the ghosts in (12). For precision, the counting here is **ordinary polynomial order**, with each of $c,z,\tau$ assigned one and each dual source one. Indeed each coefficient of $H_c$ has at most two of each. Any derivative hitting $X$ in $H_c$ leaves at most one of each, since the quadratic shift in (10) is independent of $X$. The term with three distinct factors in (8) has two such derivatives. Other terms have at most two factors. Neither $\delta$ nor its coefficients have positive ghost or dual order except for the explicit Lie frame term with two dual derivatives, whose net dual degree is negative. The upper bound need not be sharp.

Define $l_n^{H_c}$ by the same commutator formula with $\mathscr D$, including $l_0^{H_c}=m_c$. For $n>0$ these are $\sum_{j=0}^{3-n}l_{n+j}(H_c^{\otimes j},\,\cdot\,)/j!$. The identities are exactly
$$
    \sum_{r=0}^n\ \sum_{\sigma\in{\rm Sh}(r,n-r)}
      \epsilon(\sigma)\,
        l_{n-r+1}^{H_c}\!\left(
           l_r^{H_c}(A_{\sigma(1)},\ldots,A_{\sigma(r)}),
                          A_{\sigma(r+1)},\ldots,A_{\sigma(n)}\right)=0 .
                                                                    \tag{13}
$$
Use the Koszul sign of the displayed arguments. For an even formal test $F$ expand $K(F)=e^{-F}\mathscr D(e^F)$ in its homogeneous Taylor coefficients. Conjugating $\mathscr D^2=0$ by $e^F$ gives zero when its first-order bracket acts on $K(F)$ since $K(F)^2=0$. Equating coefficients of $F$ and polarizing with independent variables of matching parities gives (13). In particular the unary square is $-l_2^{H_c}(m_c,\cdot)$, and the next relation contains the $l_3^{H_c}$ term with the defect. Formula (8) determines that operation. There is no infinite tower of independent higher brackets on these finite centered coordinates.

## 6. No inverse at a zero of the weight

The only division by an even weight in the calculations above is notation on the interior. Globally use (5) and (11) **multiplied by** $W_0$: in the pushforward replace $\rho_0^{-1}$ by $e^{-\eta^TCD\eta/2+\chi^TC\chi/2}$ and include $W_0$ inside $\Delta_{\rm full}$. This is a smooth weighted operation. The fermionic exponential inverse is always a finite polynomial. A repeated equation can be applied by using the differential on densities, or by extending the products of logarithmic derivatives as in the following lemma.

**Collar lemma.** For the collar (1) of Regulator, every fixed product of ordered derivatives of $\log w$ on $\{w>0\}$ times $w$ extends smoothly by zero to $\{w=0\}$. Each fixed further derivative is bounded by $C_{\alpha,\varepsilon} w^{1-\varepsilon}$, for every $0<\varepsilon<1$. The same holds with $w^\theta$ for fixed $\theta>0$ and right side $C w^{\theta-\varepsilon}$ for $0<\varepsilon<\theta$.

Indeed each factor $b$ of the cap function $f$ has derivatives bounded by a polynomial in $(1-u)^{-1}$ times $b(u)$ where it is positive, and is flat at the endpoint. Chain and product rules on the compact group give $|D^\alpha f|\le C_{\alpha,\delta} f^{1-\delta}$. Differentiate the second factor in the defining convolution for $w$. Its translate has these bounds too, in any fixed smooth chart on the compact group. Since $0\le f\le1$ and Haar is a probability, concavity gives
$$
                |D^\alpha w|\le C_{\alpha,\delta} w^{1-\delta}
                            \qquad(0<\delta<1).
$$
A logarithm derivative of positive order is a sum of products of $D^\beta w/w$. For a fixed number of all further differentiations the total number of these factors is bounded. Choose $\delta$ small enough for the desired exponent. All interior derivatives then tend to zero at the zero set. They give smooth zero extensions by induction on the derivative order: on a coordinate line through a zero, bound the difference quotient by the supremum of the first derivative on the intervening positive intervals, starting at their zero endpoints. This also applies at boundary accumulation points. Products for distinct plaquettes are handled separately before pullback to link space. Smooth Wilson factors can be included by the Leibniz rule, with polynomial costs in the Wilson coefficient per fixed derivative order.

This proves the weighted identities through arbitrary fixed repetitions for this cap. At no stage do they need an open set on which the **vacuum** Pfaffian is invertible. They concern the actual finite order algebra, with the continuum limitations on the rigid equations stated in BV and Matter BV.
