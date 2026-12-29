# Selecting among equal-dimensional vacuum branches

At fixed lattice the [small-mass coefficient](hyper_mass.md) sums the largest-dimensional pieces of the scalar quotient. What happens when two have the **same** dimension, but different numbers of photons? For the original half-overlap action the weak continuum sequence picks the larger stabilizer dimension. This second selection is exponential in the number of sites. We give the remaining mixture explicitly, including finite stabilizer actions on massive colors.

## 1. Statement and a tie

Keep the full hypermultiplets and original vertex of Hyper mass, taking the soft limit first. Use $n$ now for the lattice side, $V=n^4$, and $n_c$ for the complex dimension of the chiral colors. In particular
$$
  a=h+m/2,\quad b=d+n_c-a,\quad k=d-h,\quad l=2n_c-k-m,\qquad
                              3k+l=2b .                            \tag{1}
$$
Let $n\to\infty$ through even integers and $g^2 n^4\to0$. Use the rescaled modulus $\widehat q=\sqrt V q$ in the conical quotient of Hyper mass. The following are the two selection rules for the ordered limits.

1. Retain the largest **real** quotient dimension $m$ from [Counting (2)](hyper_branches.md).
2. Among those regular parts retain the largest $h=\dim H$. The other parts of the same dimension have relative mass at most $C e^{-c V}$ at the second limit.

On the retained parts take the probability law proportional to
$$
        e^{-|\widehat q|^2/2} d{\rm vol}(\widehat q)
                          \,\frac{u^3}{|F|}\,\mathcal I_H ,
       \qquad T=H^0,\quad u=\operatorname{vol}T,\quad F=H/T .       \tag{2}
$$
Here $T$ is central in $H$; the strictly positive coefficient $\mathcal I_H$ is specified in (4). Euclidean covolumes use the original metric. The whole conclusion on moduli is convergence in total variation, after the first soft limit. It concerns this **ordered** sequence, which can also be implemented by a suitable diagonal. We do not assert a rule independent of the starting regulator.

A tie occurs for $G=U(1)^2$ with three full hypermultiplets of charges
$$
                         (1,0),\quad (0,1),\quad (-1,-1).
$$
A generic Coulomb pair gives $m=4$, $h=2$. There is full breaking with $m=4$, $h=0$: take the three $Q$ entries equal to one and $\widetilde Q=0$. Their real moments sum to zero and the holomorphic moments vanish. An intermediate one-torus can fix at most one charged hypermultiplet. Its remaining one-dimensional gauge factor cannot be broken by one hyper at zero moment, since $|Q|^2=|\widetilde Q|^2$ and $\widetilde Q Q=0$ force both entries to vanish. Thus both displayed branches contribute in Hyper mass (3) at fixed lattice, and only the Coulomb branch survives the second limit.

## 2. Keeping the flat determinant

Let $D_0(n)=\det{}'\Delta$ on one real scalar color with periodic shifts. For $\alpha\in\mathbb R^4/\mathbb Z^4$, write $D_\alpha(n)$ for the product of the nonzero grid values of
$$
              K(p)=4\sum_\mu\sin^2(p_\mu/2),
       \qquad p=2\pi(j+\alpha)/n .
$$
Set $\sigma=(1/2,1/2,1/2,1/2)$ and use
$$
              \mathfrak c_\alpha=\lim_n
                     \frac{D_0(n)}{n^2 D_\alpha(n)}
                         \qquad(\alpha\ne0).
$$
This finite strictly positive constant is given by [Component torus (5)](component_torus.md). Use $p_0,\widetilde p_0$ for the AP Pfaffians of $D,1-D$ on a trivial real color.

For a based ordered commuting four-tuple in $F$ admitting commuting lifts, choose such lifts and multiply them independently by probability Haar elements of $T$. Denote their flat links by $U$. Decompose the real module $B$ of Hyper mass (1) over the complex numbers into simultaneous characters of the lifted tuple, with angles $\theta$ in units of a turn. Count multiplicities. Then
$$
          \frac{\widetilde p_B(U)}{\widetilde p_0^b}
                   \longrightarrow
              \prod_\theta A(\theta+\sigma),\qquad
       A(\alpha)=
       \begin{cases}
          (\mathfrak c_\sigma/\mathfrak c_\alpha)^{15},&\alpha\ne0,\\
                                  0,&\alpha=0 .
       \end{cases}                                                 \tag{3}
$$
Indeed use [Component torus (8)](component_torus.md) at each fixed angle and [the fifteen-corner identity (2)](higgs_reduction_limits.md). The entire ratio is bounded uniformly by [Holonomy (2)](holonomy.md) and the same identity. No continuous choice of individual eigenvectors through a collision is needed. Define
$$
         \mathcal I_H=\sum_{\text{based tuples with commuting lifts}}
                           \int_{T^4} \prod_\theta A(\theta+\sigma)
                                              \,d{\rm Haar}_{T^4}.  \tag{4}
$$
This is a **sum**, not an average, over the stated tuples. Write $\mathcal I_H(n)$ for the same expression with the left side of (3). Bounded convergence gives $\mathcal I_H(n)\to\mathcal I_H$. The trivial component tuple and a neighborhood of trivial holonomies give a uniform positive lower bound by the AP nonresonance there.

The actual residual determinant in this result is a single complementary Pfaffian on $B$, which need not be given to us as an even power. Repeat [Cartan comparison](extended_cartan.md) with this factor divided by $\widetilde p_0^b$. On the exact sheet use
$$
 \left|\frac{\widetilde p_B(U')-\widetilde p_B(U)}{\widetilde p_0^b}\right|
           \le |P_n(U')-P_n(U)|^{1/2}\le C Q e^{C Q^2}              \tag{5}
$$
from [Complementary variation (1)](complement_variation.md) for $j=1$ and nonnegative Pfaffians. Here $Q=g\|d_1^\dagger X\|_2$ in the notation of Cartan comparison. Thus (8)–(9) there give $O(g n^2)$ instead of $O(g^2 n^4)$ for the determinant error, still tending to zero. This also holds in the weighted variation with bounded-coefficient linear forms of $X$. The bad-sheet estimate uses the same lower bound on the normalization with a square root. This proves the gauge comparison for the exact residual law of every branch.

## 3. Exact powers left in the comparison

Write $\mathcal W_g(1)$ for the product of all gauge weights at identity. The residual compact integral in Hyper mass (2) has the asymptotic
$$
 \frac{\mathcal J_H}{\mathcal W_g(1)}
   = (1+O(g n^2))\, \widetilde p_0^{\,b}
       |F|^{-3V-1}\,\mathcal I_H(n)
       \frac{(\sqrt{2\pi}\,g)^{3h(V-1)}}
                  {u^{3(V-1)} n^{-2h}D_0(n)^h}.                   \tag{6}
$$
To see the component factor, there are $|F|^{V-1}$ fields per based tuple over the $4V$ independent probability counting denominators. For the torus coefficient the residual system is untwisted because $T$ is central. The exact two-cochain rank is $3h(V-1)$ and its covolume is $u^{3(V-1)}n^{-2h}D_0(n)^h$ by [Component torus (4)](component_torus.md) for the trivial action. The remaining integral is the Gaussian one on that subspace. This and (5) give (6) with the shown error **before** normalizing. For $h=0$ the only leading configurations are flat component links, in agreement with this same expression.

Multiply (6) by $K_H$ of Hyper mass, using $\operatorname{vol}H=|F|u$. All factors that depend on $H$, up to the stated relative error and a common factor independent of the branch, are exactly
$$
       \frac{u^3}{|F|}\,\mathcal I_H(n)\, R(n,g)^h,\qquad
       R(n,g)=\frac{n^2}{(\sqrt{2\pi}\,g)^3 D_0(n)}
                                  \frac{4^V p_0}{\widetilde p_0}.  \tag{7}
$$
In more detail the two $g$ powers sum to $3dV-3h$, the Gaussian normalization exponent of $2\pi$ is $(3dV-m-3h)/2$, the spinor denominator $2^{2bV}$ gives $4^{hV}$ up to a common factor, and the identity and complementary Pfaffian powers give $(p_0/\widetilde p_0)^h$ by (1). The modulus scaling gives the same $V^{-m/2}$ on every such piece. The volume in (2) is that of the full quotient, including the normalizer identifications.

To prove exponential selection, use the symbol $d(p)=(1+W(p)/\omega(p))/2$ of Component torus (8), where $W=K/2-1$, $\omega^2=W^2+\sum_\mu\sin^2 p_\mu$. Then on the AP grid
$$
    \frac{4d(p)}{1-d(p)}
        =\frac{4(\omega+W)^2}{\sum_\mu\sin^2 p_\mu}
        \ \ge\ \frac{K(p)^2}{\sum_\mu\sin^2 p_\mu}
        \ \ge\ K(p).                                               \tag{8}
$$
Indeed $\omega^2=1+2\sum_{\mu<\nu}(1-\cos p_\mu)(1-\cos p_\nu)\ge1$, and $\sum\sin^2 p_\mu\le K$. No AP point is a sine zero for even $n$. On an open box about $p=(\pi/2,\pi/2,\pi/2,\pi/2)$ the ratio to $K$ is uniformly greater than one. A positive fraction of the grid lies there for all sufficiently large $n$. Multiplying (8) on the entire grid yields
$$
             \frac{4^V p_0}{\widetilde p_0}\ge e^{cV} D_\sigma(n).
$$
Consequently $R(n,g)\ge c' g^{-3}e^{cV}$ by the nonzero limit defining $\mathfrak c_\sigma$. This direction of selection depends also on the charged complementary determinant. A count of massless fields alone would not give (8).

There are only finitely many conjugacy types of stabilizers for this linear compact action. For a short justification use the unit sphere. A neighborhood of any orbit has the types of a linear stabilizer representation in the normal slice to that orbit **inside the sphere**. Indeed the equivariant normal exponential gives a tube with a unique nearest orbit point. Its slice dimension is strictly less than the original representation dimension. Induction on dimension and a finite cover of the sphere prove finiteness, adding the origin when needed. All constants can therefore be taken over a fixed finite list. The Gaussian quotient volume on each type in the leading family is finite by Hyper mass (3) at one fixed box, and every nonempty regular type has positive volume. Combining (7)–(8), bounded convergence in (4) and the common modulus rescaling proves (2) and the asserted second selection.

In particular conditional expectations of the local curvature on the retained types have the same Gaussian comparison as in [Extended continuum section 3](extended_continuum.md) in each orthonormal torus frame, by (5). The result allows holonomies as bounded spectators, with their actual limiting law given by the summands and integrands of (4) after normalization. It does not identify the law of charged microscopic spinors by replacing their complementary matrix by a constant.

[Checks](check_hyper_selection.py) test the tie, all powers including the finite component count, and the strict grid inequality.
