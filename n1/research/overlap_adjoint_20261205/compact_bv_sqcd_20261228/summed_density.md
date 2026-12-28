# A unit exterior density for the summed spinor

There are two natural elimination orders for the doubled fermion. [Centered BV](centered_bv.md) eliminates the algebraic copy at fixed principal spinor and then changes the product on source symbols. Here we integrate **at fixed sum** and keep ordinary exterior multiplication on that sum. The cost is an undivided polynomial density which may have zero constant term. It has norm one at every supported configuration, and all original rows are recovered by local differential operators. The [weighted BV calculation](summed_bv.md) uses this order to keep a compact chiral action even for a single gluino.

## 1. Exact pushforward

Use one or a direct sum of the free doubled blocks of [Regulator (7)–(9)](regulator.md), including every algebraic partner. For pure SYM one can adjoin the independent normalized $X$ if needed. The color is real orthogonal and the charge form $C$ is the sitewise unitary skew matrix. Write $n$ for the complex number of odd coordinates in the **one** original column $\eta$ and use $L=\eta+X$. At fixed links define the exterior polynomial
$$
 \begin{split}
   \mathcal B_D(L)&=\int d\eta\,\exp S(\eta,L),\\
   S(\eta,L)&=\tfrac12\eta^T C(D-1)\eta+\eta^T C L
                                          -\tfrac12 L^T C L .       \tag{1}
 \end{split}
$$
The full density at these links and scalars on the new variables is $W_g e^{-S_s}e^{Y(L)}\mathcal B_D(L)$, with the full original Yukawa and superpotential terms $Y$. The linear change from $(\eta,X)$ to $(\eta,L)$ has determinant one. Thus the remaining integral including $dL$ gives the original answer for **every** test of the summed fields. In particular $\int dL\,\mathcal B_D=p_D=\operatorname{Pf}(C D)$ and $\mathcal B_D(0)=\widetilde p_D=\operatorname{Pf}(C(1-D))$ with the stated orientation. Both can vanish.

Let $\partial$ denote the column of left derivatives in $L$, and set
$$
     O=L+C^{-1}\partial .
$$
A row test $\eta_i$ in front of an ordered polynomial of principal rows gives $O_i$ acting on its integrated polynomial. Indeed $\partial_L S=C(\eta-L)$, and differentiating past earlier odd factors and moving this row to the front cancel signs. Thus, in any combined source coefficient, first place the $L$ rows to the left using the exterior signs. Then
$$
            \int d\eta\,F(L)\eta_{i_1}\cdots\eta_{i_k} e^S
                       =F(L) O_{i_1}\cdots O_{i_k}\mathcal B_D.    \tag{2}
$$
Use $X=L-\eta$ before reordering. In particular this is not a substitution of $O$ into an unordered polynomial. The anticommutators are $\{O_i,O_j\}=0$ and $\{O_i,L_j\}=(C^{-1})_{ij}$. The second is an onsite contact.

For an independent odd column $\ell$ and the convention $\ell^T\eta$ the generating identity is
$$
 \boxed{\displaystyle
  \int d\eta\, e^{S+\ell^T\eta}
    =\exp\!\left(\ell^T L-\tfrac12\ell^T C^{-1}\ell\right)
                         \mathcal B_D(L-C^{-1}\ell).}              \tag{3}
$$
In fact $C(-C^{-1}\ell)=-\ell$ in the cross term of (1) gives precisely $\ell^T\eta$. The other two terms in the exponential are the change of the last term of (1). The minus sign on the quadratic contact uses the shift of the **density**. The different sign in [Centered BV (10)](centered_bv.md) is for the symbol of the **test**, in the opposite elimination order. Equation (3) also holds when $\ell$ depends on other fields or antifields independent of $\eta,L$. With a second source $b^T X$ multiply by $e^{b^T L}$ and replace $\ell$ by $\ell-b$. These formulas preserve arbitrary ordered coincident rows.

A useful check at vanishing background is $D=0$. Then $\mathcal B_0=1$ in this normalization. Formula (3) still has the contact even though the derivative of $\mathcal B_0$ vanishes. At $D=1$ the cross term saturates the entire integral at top $L$ degree. The shift of that top form is essential. Neither case requires a propagator.

## 2. Exact norm and annihilators

Give $L_{i_1}\cdots L_{i_k}$ with strictly increasing labels the orthonormal basis norm. Then
$$
   \boxed{\displaystyle
      \|\mathcal B_D\|_2=1,\qquad
         \alpha\,\mathcal B_D=0,\qquad
         \alpha=D L-(1-D)C^{-1}\partial .}                         \tag{4}
$$
These are statements at fixed links on the **whole** exterior space. For a proof of the norm first suppose $1-D$ invertible. Completing the square in (1) gives
$$
       \mathcal B_D=\widetilde p_D\exp(\tfrac12 L^T C K L),
                                  \qquad K=D(1-D)^{-1}.
$$
The matrix $C K$ is skew by $D^T C=CD$. For a skew $A$ the squared norm of its exterior Gaussian is $\det(1+A^\dagger A)^{1/2}$, by unitary reduction to two by two alternating blocks. Thus
$$
          \|\mathcal B_D\|_2^4
             =\det[(1-D)^\dagger(1-D)+D^\dagger D] .
$$
This extends by continuity using $(1-\epsilon)D$ if necessary. The circle relation $D+D^\dagger=2D^\dagger D$ gives the assertion. In particular the formula is valid when **both** $D$ and $1-D$ have kernels.

Integrating the $\eta$ derivative in (1) and using (2) gives $(1-D) O\,\mathcal B_D=L\,\mathcal B_D$, which is the second identity in (4). The $\alpha_i$ obey $\{\alpha_i,\alpha_j\}=0$, $\{\alpha_i,\alpha_j^\dagger\}=\delta_{ij}$ by the skew symmetry of $D C^{-1}$, the circle identity and normality. Their common annihilator space is one-dimensional. Indeed the $2^n$ products of distinct $\alpha_i^\dagger$ on the vector (4) are orthonormal by those relations. The orientation in (1) fixes the phase of the unit vector globally.

## 3. Marked bounds

On this space $\{O_i,O_j^\dagger\}=2\delta_{ij}$, so $\|v^T O\|\le\sqrt2\|v\|_2$. Multiplication by $v^TL$ and the derivative $v^T\partial$ each have bound $\|v\|_2$. Thus any ordered test as in (2) with $k$ principal and any number of summed unit rows costs at most $2^{k/2}$ in exterior norm. For variable coefficients first bound the coefficients or keep the indicated factors. No volume or mass appears in this estimate. For a link derivative, with $B=\dot D$,
$$
             \dot{\mathcal B}_D=\tfrac12 O^T C B O\,\mathcal B_D,
         \qquad \|\tfrac12 O^T C B O\|\le\|B\|_1 .                \tag{5}
$$
The first assertion follows by a marked differentiation of (1) and then (2). The second follows by singular decomposition and the two row bounds, with $\|\cdot\|_1$ the trace norm. For an ordered list of $q$ link derivatives in a chart or specified frames, the resulting bound on the differentiated density is
$$
     \sum_{\pi\ {\rm partition\ of}\ \{1,\ldots,q\}}
                        \prod_{B\in\pi}\|\partial_B D\|_1 .         \tag{6}
$$
Use the original derivative order within each block. This follows by Leibniz and (5), or by marking (1) directly. Apply link derivatives of any **test rows** separately.

For fixed $q$, fixed representation and fixed Wilson gap, the trace norms in (6) on single-link directions of norm at most one are bounded independently of the volume. More precisely a nonempty block has bound $C_q e^{-\epsilon_q \ell(B)}$ with $\ell(B)$ a shortest connected lattice tree length meeting the marked bonds of that block. To see this take a fixed pair of resolvent contours around the positive and negative spectra of the Hermitian Wilson matrix. They stay a fixed distance from the spectrum by [Regulator (3)](regulator.md). Each derivative of the sign is a finite sum of integrals of products of resolvents separated by derivatives of that matrix. The latter have bounded rank and norm and are supported on the marked endpoints, or vanish for distinct links differentiated in the same matrix. A resolvent has uniformly bounded norm and exponential off-diagonal decay. Conjugating by $e^{\epsilon\,{\rm dist}(\cdot,E)}$ for the endpoint set $E$ changes the finite-range Wilson matrix by $O(\epsilon)$ in norm by row and column sums, preserving the resolvent bound for fixed small $\epsilon$. This proves the decay for the intervening restricted resolvents. Keep the outside resolvents in operator norm and one finite-rank factor in trace norm. The ordered endpoint distances control $\ell(B)$ up to a fixed additive constant. The spin signs have modulus one throughout.

The exterior estimate is **before** multiplication by $e^{Y(L)}$ and by the bosonic weight. For instance $\|\exp(L^T A L/2)\|_{\rm op}$ for multiplication is bounded by $\exp(\|A\|_1/2)$, which can be extensive. Neither (4) nor (6) gives a volume-independent bound after dividing by the integrated vacuum. One can use (4)–(6) directly on individual coefficients, including small-support tests with the other factors left as separate exterior pairings.

[Finite checks](check_summed_density.py) compare the contacts, the unit norm, the annihilators and link variations by direct exterior integration.
