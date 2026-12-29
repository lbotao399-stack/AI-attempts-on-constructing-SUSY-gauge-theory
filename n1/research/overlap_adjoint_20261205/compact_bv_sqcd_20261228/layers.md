# A nearest-neighbor realization with finitely many layers

We give another regulator of pure SYM and vectorlike SQCD for every compact gauge group of [Regulator](regulator.md). A stack of auxiliary Grassmann fields realizes a rational approximation to the overlap **including its determinant weight**. Its action involves only adjacent layers and adjacent physical sites. It admits the usual reversing reflection on **all** the fields. No admissibility condition or weak coupling is needed for the exact elimination formula or the [positivity theorem](layers_positive.md). An admissible gap gives quantitative accuracy for the spin kernel.

The power ratio used here is related to the familiar polar approximations of the sign function and finite fifth-direction formulations of lattice fermions. The point here is the oriented real-fermion integral, its extra gauge weight, the interaction on the summed spinor and the compatible source and reflection conventions.

## 1. Local formula

Use one real spin-color block at a time. Let $N$ be its total complex spin-color-site dimension, a multiple of four. Write $J=J_{\rm spin}$, $C=-J\Gamma$, and $H$ for the Hermitian Wilson generator with diagonal $3\Gamma$, the four signed cuts and the actual orthogonal link transports. Use $m\ge1$ auxiliary layers and arbitrary real steps $r_j\ge0$. Both can vary between invariant blocks. Let $\eta$ be the original principal spinor and $\chi$ its independent algebraic spinor. At each layer introduce **independent** Grassmann columns $\bar b_j,b_j$ in the same space and spin frame, with the same AP signs. The bar here is a label. Put
$$
                  w_j=b_j+b_{j+1},\quad
                  \bar w_j=\bar b_j+\bar b_{j+1},\qquad
                  b_{m+1}=\bar b_{m+1}=0 .
$$
With positive exponential convention the spin exponent before the interaction is
$$
 \begin{aligned}
  A_{\boldsymbol r}={}&
      \tfrac14\eta^T C\eta-\tfrac12\chi^T C\chi
       -i\eta^T(\bar b_1+J b_1)
       +\bar b_1^T J\bar b_1-b_1^T J b_1\\
    &+2\sum_{j<m}\left(\bar b_j^T b_{j+1}-\bar b_{j+1}^T b_j\right)
       +2\sum_{j=1}^m r_j\bar w_j^T H w_j .                        \tag{1}
 \end{aligned}
$$
Use layer order $\bar b_1,b_1,\dots,\bar b_m,b_m$ with the same increasing order on each copy. Multiply their Berezin integral by
$$
                             2^{N/2-mN}.                            \tag{2}
$$
There are no new gauge links in the layer direction. All terms use the original site gauge frames. In particular the $H$ term can connect two successive layers across a physical bond. The range is at most one in each of the two directions, with no diagonal in two distinct physical directions. The extra variables need no kinetic prescription outside (1).

Keep the original centered field $L=\eta+\chi$ on each block. Multiply by the gauge weight, the scalar hopping, $e^{-V_s}$ and the onsite exponential $\exp\mathcal Y(L)$ of [Heat action (2)–(4)](heat_action.md) **once**, with any specified confining data there. In particular the gauge Yukawa matrix in (3) there is allowed with a superpotential Hessian. The action is local in an ordinary four-dimensional box with finitely many variables per site.

## 2. Elimination and orientation

Define real polynomials
$$
        p(h)=\prod_j(1+r_j h),\quad q(h)=p(-h),\qquad
        d(h)=p(h)^2+q(h)^2,\qquad
        s(h)=\frac{p(h)^2-q(h)^2}{d(h)} .
$$
The denominator is positive on the real line, including at any zero of one product. Define
$$
  D_{\boldsymbol r}=\tfrac12(1+\Gamma s(H)),\qquad
  \mathcal C_{\boldsymbol r}=\det d(H)^{1/2}
                         =\prod_{\text{quaternionic lines }i}d(h_i).
                                                                    \tag{3}
$$
The second factor is the positive square root. We have the polynomial identity in the remaining odd variables
$$
    2^{N/2-mN}\int d\bar b\,db\, e^{A_{\boldsymbol r}}
        =\mathcal C_{\boldsymbol r}
              \exp\left(\tfrac12\eta^T CD_{\boldsymbol r}\eta
                                   -\tfrac12\chi^T C\chi\right).    \tag{4}
$$
Thus (4) holds with **every** boundary insertion, including all orders of the interacting and antifield exponentials independent of the extra fields. At zero steps $D_{\boldsymbol r}=1/2$, $\mathcal C_{\boldsymbol r}=2^{N/2}$. At a step with $r_j h=1$ the corresponding $s(h)$ is exactly one. This does not require $D_{\boldsymbol r}$ to be invertible.

**Proof.** The only part of the spin matrix involving the layers is symplectically diagonalizable in quaternionic Wilson pairs. More precisely take a unitary symplectic eigenframe $U$ for $H$, using $H^TJ=JH$. Write $b=U b'$, $\bar b=\bar U\bar b'$, $\eta=U\eta'$. All layer pairings in (1) retain their matrices, with $H$ diagonal, since $U^T\bar U=U^T JU J^{-1}=1$. The $\eta$-only skew term is carried along as $U^TCU$, which need not be diagonal. All full blocks have even dimension and the frame change has determinant one.

On an eigenpair with value $h$ eliminate the bulk from the far end. Put $x_j=r_j h$. If the remaining mixed term at row $j+1$ is $2t_{j+1}\bar b_{j+1}^Tb_{j+1}$, the two-row mixed matrix, without the common 2, is
$$
                   \begin{pmatrix}
                      x_j & 1+x_j\\
                      -1+x_j & x_j+t_{j+1}
                   \end{pmatrix}.
$$
The new coefficient is $t_j=(1+x_j t_{j+1})/(x_j+t_{j+1})$, starting at $t_m=x_m$. Introduce $\alpha_m=x_m,\ \beta_m=1$ and iterate
$$
    \alpha_j=x_j\alpha_{j+1}+\beta_{j+1},\qquad
    \beta_j=\alpha_{j+1}+x_j\beta_{j+1}.
$$
Thus $t_j=\alpha_j/\beta_j$ and
$$
    \alpha_1+\beta_1=p(h),\qquad
    \alpha_1-\beta_1=(-1)^m q(h).
$$
The product of the $m-1$ pivots is $\beta_1$. For a mixed scalar pivot $2v$ on a pair, in $\bar b,b$ order the skew Pfaffian is $-4v^2$. The last boundary matrix and its coupling row to the principal fields are
$$
       2\begin{pmatrix}J&t_1 I\\-t_1 I&-J\end{pmatrix},\qquad
                         -i[\,I,\ J\,] ,
$$
where here $J$ is the two-by-two pair matrix. The first Pfaffian is $-4(1+t_1^2)$. Its Schur correction to the $\eta$ block is $-J t_1/(1+t_1^2)=-J s(h)/2$. Indeed the displayed two-by-two block matrix without the 2 squares to $-(1+t_1^2)I$. Returning to the original frame gives $C/2-Js(H)/2=CD_{\boldsymbol r}$. This calculation never commutes $\Gamma$ with $H$.

Collecting pivots gives $(-4)^m(\alpha_1^2+\beta_1^2)=(-4)^m d(h)/2$ per quaternionic pair. The sign is positive in the full product since $N/2$ is even. The powers of two cancel exactly with (2). Rearranging entire pairs to perform these operations has even permutation parity. The proof initially used nonzero intermediate pivots. The layer Pfaffian formula is polynomial and has no real zero in its final form. The inverse used for the total Schur complement therefore exists everywhere on this real spectrum. Both identities extend by continuity, including $h=0$ and vanishing steps. This proves (4).

## 3. Sign accuracy and cost

One has $|s(h)|\le1$ and $s(-h)=-s(h)$. For $h>0$ put $e(h)=|q(h)|/p(h)$. Each factor of $e$ lies in $[0,1]$. Then
$$
 \tfrac12(1-s(h))=\frac{e(h)^2}{1+e(h)^2},\quad
 1-s(h)^2=\frac{4e(h)^2}{(1+e(h)^2)^2},\quad
 \log d(h)=2\sum_j\log(1+r_j h)+\log(1+e(h)^2).                     \tag{5}
$$
On a gapped interval $\delta\le |h|\le \Lambda$ there are several useful choices.

* Equal steps $1/\sqrt{\delta\Lambda}$ give $e(h)\le[(\sqrt\Lambda-\sqrt\delta)/(\sqrt\Lambda+\sqrt\delta)]^m$ by evaluating the two endpoints.
* Cover $[\delta,\Lambda]$ by $L=\max(1,\lceil\log_2(\Lambda/\delta)\rceil)$ successive dyadic intervals beginning at $\delta$. Use one reciprocal geometric center for each full interval, repeating the list $k$ times. Every positive $h$ in range has at least one factor per list bounded by $(\sqrt2-1)/(\sqrt2+1)$. Hence the error in operator norm of the half-overlap is at most $[(\sqrt2-1)/(\sqrt2+1)]^{2k}$ in $kL$ layers. There is no optimality claim.
* For fixed $u$ take $r_j=u/(2m)$. Then $p(h)^2,q(h)^2\to e^{uh},e^{-uh}$ uniformly on every bounded interval. This recovers **both** the finite-heat action and its weight in finite volume. The orders $m\to\infty$ at fixed $u$ and at fixed strictly positive step correspond to different targets.

For the first two choices, on the positive spectral interval the ratio $q/p$ is analytic. On a sufficiently small fixed contour enclosing that interval in the right half-plane each one-list product has modulus bounded by any chosen constant strictly between its real interval maximum and one. Use $p/q$ on the negative side. Resolvent insertion as in [Heat action section 4](heat_action.md) bounds fixed derivatives of the error kernel, with spatial exponential decay and a geometric factor in the number of lists. The chiral defect is $\frac12\Gamma(1-s(H)^2)$. For a gauge derivative the heavy force is $\frac12\operatorname{Tr}[(d'/d)(H)\,\delta H]$.

Even at an excellent sign approximation the first term of $\log d$ in (5) is present. It can grow linearly in the number of repeats, is gauge dependent and changes the physical trajectory. The real weight (3) cannot be discarded in the positivity argument. There is no exact cutoff SUSY conclusion here.

See [the dense formulas](layers.py), [the comparison of local and spectral matrices](check_layers.py) and [positivity on the full stack](layers_positive.md).
