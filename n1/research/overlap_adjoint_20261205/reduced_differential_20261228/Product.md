# A product with zero free value and a forced finite-scale component

This is a further consequence of [First](First.md) under the same analytic hypotheses. It concerns the **reduced bilinear comparison maps** of §3, obtained from separated profiles. It gives a lower bound that one would miss by setting their zero free entries equal to zero at finite normalization level. There is no assertion of a canonical multiplication at coincident physical points.

## Statement

Fix $L\ge6$, the complements of First, and any one of the product constructions of §3 with the specified moments and disjoint supports. Use its centered unvaried expansion, precompose by $i_l$ on both inputs and postcompose by $\pi_l$. Retain the assigned weight and charge. Denote this map by $P_l$. Use $J_i,S,B,C^0$ of First (7), $X=X_{e_1}$ and $Z=Z_{e_1}$. In particular $J_i$ in this note is the jet $x_i\cdot b$. Define
$$
      R_l=\Pi P_l(J_1,X),\qquad
      W=-(p_1 S)Z,\qquad Y=(p_1 S)X ,
$$
where $\Pi$ retains the highest line in each copy of opposite spin two, with $p_1$ the raising-direction variable. The input space for $R_l$ has $n=1$, $c_{\rm ph}=0$ and $N\le6$. Use the same spin projector after applying $T_l$, which commutes with that group. Products without $P_l$ are free jet products.

By the exact sector restrictions of (7) at finite $l$, write
$$
 T_l J_i=\alpha_l p_i S,\qquad T_l B=\gamma_l C^0,\qquad T_l Z=\zeta_l X.
$$
The three scalars are eventually nonzero, with
$$
  |\alpha_l|\asymp|\gamma_l|\gtrsim M^{-4\epsilon},
  \qquad |\gamma_l|=o(|\zeta_l|),\qquad \epsilon=1/100 .
$$
There is a unique scalar $a_l$ such that $R_l-a_l W\in\ker T_l$, and
$$
 \boxed{\displaystyle
     a_l=-\frac{\alpha_l}{\zeta_l}(1+o(1)),\qquad
     \operatorname{dist}(R_l,\ker T_l)\asymp
            \frac{|\gamma_l|}{|\zeta_l|}.}
$$
In particular $R_l\to0$ but $M^{4\epsilon}\operatorname{dist}(R_l,\ker T_l)\to\infty$. Even adding an arbitrary $T_l$-closed correction cannot reduce this component to $O(M^{-4\epsilon})$. Constants refer to a fixed finite space, fixed norm and fixed choices of profiles.

## 1. The shell transfers the curl lower bound before division

At fixed weight and charge the allowed outputs of $T_l$ have $(N',r')=(N-4s,r+1-4s)$, $s\ge0$. Hence $T_l S=T_l X=0$ exactly, since their weight would become negative. On $J_i,B,Z$ the multiplicities are those in First (7), using equivariance of the finite cancellation. In particular the two $J_i$ have one common coefficient. First (4) gives $|\gamma_l|\gtrsim M^{-4\epsilon}$. First (3) and $\delta B=0$ give $\gamma_l=o(|\zeta_l|)$.

Use the shell on $B,S$ with $g=z_1$, and write $H_l$ for the reduced matrix with these assigned tops. Use $H'_l$ for the matrix with the first top increased by $1/2$. This distinction matters even for an argument with a lower actual top. The assigned output for $H_l(B,S)$ has $n=1$, $c_{\rm ph}=-1$ and $N\le 4+2-2-1=3$. By (1) this requires $(N,r)=(3,1)$, so its entire surviving space is the doublet $J_i$. Write
$$
 H_l(B,S)=u_{1,l}J_1+u_{2,l}J_2,\qquad
          (u_{1,l},u_{2,l})\longrightarrow(0,u),\qquad u\ne0 .
$$
For the free limit, the $B$ substitution $c\mapsto z_1 b$ sends $S$ to $J_2$, up to the common nonzero factor. In the varied shell $H'_l(C^0,S)\to v p_2 S$, $v\ne0$, by Ring Lemma 4(b). In fact the Euler variation in $b$ of $z_1 C^0$ gives $-p_2(z_1x_1)+p_1(z_1x_2)=x_2$. This computation keeps the constants of the two shells separate.

Apply the chain estimate First (6) **before** division by $\|T_l\|$. It gives
$$
 \alpha_l\sum_i u_{i,l} p_i S+\gamma_l H'_l(C^0,S)=O(M^{-1+5\epsilon}).
$$
Take the coordinate dual to $p_2 S$ and divide by $\gamma_l$. The residual is $O(M^{-1+9\epsilon})$. Thus $\alpha_l/\gamma_l\to-v/u\ne0$. No estimate for the convergence rate of either shell matrix was used.

## 2. The product determines a nonzero class in the quotient

The exterior algebra gives $J_1X=0$ since $X$ uses all the components of $x_1$. However $Y\ne0$. The contribution of $x_1\cdot c_{12}$ to $(p_1S)X$ vanishes, leaving $(c_{11}\cdot x_2)X$. Both $Y$ and $W$ are highest weight of opposite spin two. The identities $\delta Z=-X$ and $\delta(p_1 S)=0$ imply $\delta W=Y$.

The projected receiving space for $T_l R_l$ is exactly the line of $Y$. Indeed its weight is $1/2$, its charge is $-1$, and $N\le6$ leaves $(N,r)=(2,1)$ or $(6,5)$. The first has no color scalar. In the second the only pattern consists of four first odd jets and one second odd jet. Write $V$ for the color triplet and $D$ for the opposite spin doublet. The four first jets contribute
$$
 \Lambda^4(V\otimes D)\simeq \Lambda^2(V\otimes D)
 \simeq (\Lambda^2 V\otimes\operatorname{Sym}^2 D)
        \oplus(\operatorname{Sym}^2 V\otimes\Lambda^2 D),
$$
using self-duality and trivial determinant. The second jet contributes $V\otimes\operatorname{Sym}^2 D$. Only $\Lambda^2 V\simeq V$ can pair with its color. The two spin triplets have precisely one spin-two highest line.

In the product chain estimate use the first-slot raised matrix $P'_l$ on the right. Since $T_l X=0$, it reads
$$
 T_l R_l=\alpha_l\Pi P'_l(p_1 S,X)+O(M^{-1+5\epsilon})
          =\alpha_l(1+o(1))Y .
$$
The second equality uses the lower bound just obtained and ordinary convergence $\Pi P'_l(p_1 S,X)\to Y$. On the same line First (3) gives $T_l W=-\zeta_l(1+o(1))Y$. Division gives the unique coefficient and its sign. Finally
$$
 \frac{\|T_l R_l\|}{\|T_l\|}
 \le \operatorname{dist}(R_l,\ker T_l)
 \le |a_l|\|W\|.
$$
Use $\|T_l\|/|\zeta_l|\to\|\delta\|$ and $|\zeta_l|\to0$. This proves both bounds, while $R_l\to0$ follows directly from its free product.

The [short check](product.py) verifies the free signs, the linear $B$ substitution, and $\delta W=Y$ with ordinary Cartesian jets. The [output](product.txt) gives three surviving monomials in $Y$. This argument and check were added after the [independent AI review](Review.md) of the two field theorems.
