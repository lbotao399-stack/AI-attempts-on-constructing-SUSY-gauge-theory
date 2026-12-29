# Changing a complementary overlap determinant near flat links

Here is an absolute estimate on the determinant appearing in [the original extended scalar limit](extended_mass.md). It holds at all flat holonomies, including where $1-D$ has a kernel. The gain uses the **absence of the constant Fourier mode of the perturbation**. It will give a quantitative [Cartan comparison](extended_cartan.md).

## 1. Estimate

Let $H$ be a compact group with central identity component $T$, a torus. Let $R$ be a fixed real orthogonal representation of dimension $k$. Use an even $n^4$ lattice with the AP shifts of [Regulator (2)–(4)](regulator.md). Take a flat $H$ field $U$ and a real $\mathfrak t$ link cochain $A$ with
$$
                 \sum_x A_{x,\mu}=0\qquad\text{for each }\mu .
$$
On $U'=U\exp(g A)$ require the supported Wilson gap in $R$. The intermediate links need no hypothesis. Write $\|\cdot\|_2$ for Euclidean norm of the whole real cochain with no volume factor, $Q=|g|\|A\|_2$ and
$$
    L(U)=1-D_R(U),\qquad
    P_n(U)=\frac{\det L(U)}{\det L(1)},\qquad
                \mathcal P_n(U)=P_n(U)^j,\quad j=1,2,\ldots .
$$
The denominator uses the trivial field in the same representation with the same spin cuts. It is strictly positive. The ratio for $2j$ complementary Majoranas is $\mathcal P_n$ since the Pfaffian square is the determinant and the fixed spin factors cancel. With constants depending on the fixed data,
$$
 \boxed{\quad
   0\le\mathcal P_n(U)\le C,\qquad
   |\mathcal P_n(U')-\mathcal P_n(U)|
                  \le C Q^2\exp(C Q^2) .\quad}                     \tag{1}
$$
In particular the gain is absolute in the fixed normalization, including at a flat zero. We never estimate a logarithm at such a zero.

The representation complexifies into simultaneous characters of the four commuting holonomies **and** $T$. One may put the flat links into seam form by ordinary parallel transport. In the complex representation a further unitary choice spreads the four phases evenly over the bonds of each direction. It commutes with the toral action in this frame. Equivalently use shifted Fourier modes on the cover. The perturbation still uses the given $A$, since $T$ is central. These are calculations on determinants, with no choice of a real Pfaffian sign on a single complex momentum block.

## 2. A matrix that is bounded on the exceptional momenta

Use $s(p)$ of [Holonomy (1)–(2)](holonomy.md) and $1-s(p)$ of [Fifteen corners (1)–(2)](higgs_reduction_limits.md). On each character the four singular values of $L(U)$ at momentum $p$ are $\sqrt{1-s(p)}$. This is comparable on the whole momentum torus to the distance to the fifteen nonzero corners. The character angle $\vartheta$ includes the spin cuts. For each such corner retain the nearest grid point, choosing any consistent tie rule. Work first at large enough $n$ that these balls are disjoint. Their distance from the respective corners is $\|\vartheta\|/n$, using the representative in $[-\pi,\pi]^4$.

On the retained spin spaces put $B=n I$ and on the others put $B=L(U)^{-1}$. This is just a conditioning matrix. It is invertible even if $L(U)$ is singular. With $D_0=L(U) B$,
$$
 \begin{aligned}
   &\|D_0\|\le C,\qquad \operatorname{rank}(D_0-I)\le60k,\\
   &|\det B^{-1}|/\det L(1)\le C,\qquad
                    \sup_x\|B(x,\cdot)\|_{\rm HS}\le C .           \tag{2}
 \end{aligned}
$$
Indeed $D_0$ is identity outside the retained modes, bounded inside. At a nonresonant angle the determinant ratio for one character is comparable to $\|\vartheta\|^{60}$ by the two cited formulas. Replacing its fifteen nearest spin blocks by $I/n$ divides this ratio by a factor comparable to $\|\vartheta\|^{60}$. This gives the determinant assertion, and the same bound at the zero angle follows by continuity of the remaining finite product. The upper bound on $P_n(U)$ also follows. The squared row norm at a site is bounded by $C n^{-4}$ times the sum of the squared block norms. The retained blocks cost $C n^2$ before that prefactor. On distance shells $l/n$ about the corners the other blocks cost at most $C(1+l)^3 n^2/l^2$ for $1\le l\le C n$. Their sum is $O(n^4)$. This proves the last estimate, including the finitely many possible near ties by a change in constants. For the finitely many small even $n$ one can instead use $B=I$, with all the estimates at those sizes by a finite constant.

The normalization itself obeys
$$
                           \det L(1)\ge e^{-C n^4}.                 \tag{3}
$$
The nearest distances are bounded below by $c/n$ for trivial color with the spin cuts. The same shell sum with $C(1+\log(C n/l))$ in place of $C n^2/l^2$, taking $C$ large, proves (3).

## 3. Perturbation in Hilbert-Schmidt and trace norms

Denote the Wilson Hermitian matrices at the two fields by $H_0,H_1$, with difference $E$. Let $E_{\rm lin}$ use only the linear term in $g A$ in the hopping matrices. Put $G_i(u)=(H_i-iu)^{-1}$. The gap gives $\|G_i(u)\|\le C/(1+|u|)$. Moreover $G_0(u)$ is diagonal in momentum in the flat frames. By the shell proof of (2),
$$
              \sup_x\|(G_0(u)B)(x,\cdot)\|_{\rm HS}
                               \le C/(1+|u|).
$$
All norms here allow the finite spin and color multiplicities. The first variations of the forward and backward links are bounded in norm by $C|g||A_e|$, and the errors by $C g^2|A_e|^2$ globally by the integral derivative formula for orthogonal exponentials. Summing rows, with only a bounded number of incident links per row, gives
$$
 \begin{split}
    \|E\|_{\rm HS}&\le C Q,\\
    \|E G_0(u)B\|_{\rm HS}
                +\|E_{\rm lin}G_0(u)B\|_{\rm HS}&\le C Q/(1+|u|),\\
    \|(E-E_{\rm lin})G_0(u)B\|_1&\le C Q^2/(1+|u|).
 \end{split}                                                       \tag{4}
$$
The last norm is the trace norm. For it decompose by individual directed links and use the fixed rank and row bound of each contribution before summing the squared link sizes.

Let $D=(L(U')-L(U))B$ and $D_1$ be its first variation at the flat point. Use the symmetric real-line formula $\operatorname{sign}H=\pi^{-1}\int_{\mathbb R}(H-iu)^{-1}du$ and take differences before estimating. By the resolvent identity the first difference uses $-G_1 E G_0$, and the error from the linear term uses
$$
         -G_0(E-E_{\rm lin})G_0+G_1 E G_0 E G_0.
$$
Restore the factor $-\Gamma/2$ for $L$ and the right multiplier $B$. Apply (4), using a product of two Hilbert-Schmidt norms for the second error. Integration in $u$ gives
$$
          \|D\|_{\rm HS}\le C Q,\qquad
          \|D-D_1\|_1\le C Q^2 .                                   \tag{5}
$$
Every diagonal **momentum** block of $D_1$ vanishes. Indeed at equal input and output momentum either directed first hopping reads the sum of $A_{x,\mu}$ in that direction times a fixed translation phase and the constant toral generator on its character. This is zero, and everything multiplying it is diagonal in momentum. In particular
$$
           \operatorname{tr}D_1=0,\qquad
               \operatorname{tr}(\operatorname{adj}D_0\,D_1)=0 .   \tag{6}
$$
Here $\operatorname{adj}$ denotes the ordinary cofactor adjugate, including for a singular matrix. It too is block diagonal by polynomial continuation. Its norm is uniformly bounded by (2), since only a fixed number of singular values of $D_0$ differ from one. No lower bound on those singular values has been used.

## 4. No small denominator in taking the determinant

For any square complex matrix $X$ one has
$$
      |\det(I+X)|\le
           \exp\{\Re\operatorname{tr}X+\tfrac12\|X\|_{\rm HS}^2\}
$$
by the scalar inequality for $\log$ on the eigenvalues of $(I+X)^*(I+X)$, with singular case by continuity. Apply this to $X=D_0-I+w D$. By (2), (5) and (6),
$$
         |\det(D_0+wD)|
                   \le C \exp(C(|w|+|w|^2)Q^2).
$$
At $Q\le1/2$ the coefficient of $w$ is $O(Q^2)$ by (5)–(6). For degrees at least two use the Cauchy bound on $|w|=1/Q$, giving a total $O(Q^2)$ at $w=1$. At $Q=0$ the difference vanishes. For larger $Q$ use the displayed bound directly. Multiplication by $\det B^{-1}/\det L(1)$ proves (1) at $j=1$. Take the difference of the two powers to obtain every fixed $j$.

This proof uses a four-dimensional shell estimate and the unshifted constant mode condition. It would not give a quadratic difference for a change in the global holonomy. [Checks](check_complement_variation.py) test a resonance, the rows and the absence of a first variation on the actual AP spin lattice.
