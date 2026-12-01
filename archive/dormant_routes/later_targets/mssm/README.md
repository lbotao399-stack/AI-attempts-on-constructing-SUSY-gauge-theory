# Four-dimensional chiral gauge theory with MSSM field content

Use three generations, two Higgs chiral multiplets, the three gauge multiplets, matter parity, and the supersymmetric limit of the minimal supersymmetric Standard Model (MSSM). The soft couplings are physically independent inputs once the supersymmetric matching is known. The [top-Yukawa calculation](higgs_mass.md) isolates one contribution to that matching.

## Fields and the finite-spacing measure

Choose Craig’s global gauge group $G_6=[SU(3)\times SU(2)\times U(1)]/\mathbb Z_6$. The table uses his integer hypercharge $y=6Y$ and Martin’s left-chiral field names. The two nonabelian entries give the color and weak representations. Matter parity acts by the sign in the last column.

| Field | Copies | Color | Weak | $y$ | Parity |
|---|---:|---|---|---:|---:|
| $Q$ | 3 | $\mathbf3$ | $\mathbf2$ | 1 | $-1$ |
| $\bar u$ | 3 | $\overline{\mathbf3}$ | $\mathbf1$ | $-4$ | $-1$ |
| $\bar d$ | 3 | $\overline{\mathbf3}$ | $\mathbf1$ | 2 | $-1$ |
| $L$ | 3 | $\mathbf1$ | $\mathbf2$ | $-3$ | $-1$ |
| $\bar e$ | 3 | $\mathbf1$ | $\mathbf1$ | 6 | $-1$ |
| $H_u$ | 1 | $\mathbf1$ | $\mathbf2$ | 3 | $+1$ |
| $H_d$ | 1 | $\mathbf1$ | $\mathbf2$ | $-3$ | $+1$ |

The quotient generator is $(e^{2\pi i/3}\mathbf1_3,-\mathbf1_2,e^{i\pi/3})$. For color triality $t=1,-1,0$ for a triplet, antitriplet or singlet, and $s=1,0$ for a weak doublet or singlet, each row satisfies $2t+3s+y=0\bmod 6$. The adjoint gauginos and the neutral bino also descend to $G_6$. [Craig, Eqs. (120)–(124)](https://arxiv.org/html/2610.09093v1#S10) · [Martin, Tables 1.1–1.2](https://arxiv.org/abs/hep-ph/9709356)

For one generation the color cubic anomaly is $2-1-1=0$. In fundamental quadratic-trace units the mixed coefficients are $2-4+2=0$ for color and $3-3=0$ for weak isospin. The abelian traces are

$$
6(1)+3(-4)+3(2)+2(-3)+6=0,\qquad
6(1)^3+3(-4)^3+3(2)^3+2(-3)^3+6^3=0 .
$$

The Higgsino charges cancel pairwise. There are $3(3+1)+2=14$ weak doublets. The adjoint wino contributes $4$ in doublet units to the usual $SU(2)$ mod-two index.

**Measure construction.** On a finite periodic spin lattice impose a common plaquette bound small enough for all overlap kernels. Pull back Craig’s one-generation measure along $[g_3,g_2,z]\mapsto\operatorname{diag}(z^{-2}g_3,z^3g_2)$ and take its tensor cube. The Higgsino representations are conjugate since the weak doublet is pseudoreal, so their two Weyl measures admit vectorlike pairing. The adjoint gauginos use Suzuki’s real-representation measure, and the bino has a link-independent measure. In this tensor product the link variations of the logarithmic measure phases add and the holonomies around every closed admissible loop multiply. Each factor satisfies its integrability condition, so the product defines a gauge-invariant measure, with a choice of constant phase per component. This argument applies to the measure with Yukawa insertions as well. The interacting fermion integral generally couples the factors. [Craig, §10.3](https://arxiv.org/html/2610.09093v1#S10.SS3) · [Suzuki](https://arxiv.org/abs/hep-lat/0009036)

## Couplings and a projected Yukawa vertex

In Martin’s ordering, $y_u,y_d,y_e$ are the three family Yukawa matrices and $\mu$ is the Higgs bilinear coupling. With the invariant gauge and spinor contractions understood, the matter-parity-even superpotential is

$$
W_{\mathrm{MSSM}}=\bar u\,y_u Q H_u-\bar d\,y_d Q H_d-\bar e\,y_e L H_d+\mu H_uH_d .
$$

At lattice spacing $a$, let $D$ be the overlap Dirac matrix in the representation of the Weyl fermion $\psi$, $\gamma_5$ the chirality matrix, and $\widehat\gamma_5=\gamma_5(1-aD)$. For the ordinary and overlap left-handed projectors $P_-=(1-\gamma_5)/2$ and $\widehat P_-=(1-\widehat\gamma_5)/2$, the Ginsparg–Wilson identity gives

$$
D\widehat\gamma_5=-\gamma_5 D,\qquad
(1-aD/2)\widehat\gamma_5=\gamma_5(1-aD/2),\qquad
P_-(1-aD/2)=(1-aD/2)\widehat P_- .
$$

In the holomorphic up-type Yukawa vertex, insert $(1-aD/2)\psi$ for each left-handed fermion in the continuum contraction $H_u\psi_{\bar u}\,y_u\psi_Q$. Both dressed fields at a site are ordinary left spinors and transform in their original gauge representations at that site. Their color contraction, the weak antisymmetric pairing with $H_u$, and $3-4+1=0$ give a gauge singlet. Exponential locality follows from that of the two overlap kernels on admissible links. The same construction dresses the matter fermion and the adjoint gaugino in the gauge–matter Yukawa vertex, with the generator insertion and its coefficient as in Martin’s Eq. (3.4.9). The [Higgs mass derivation](higgs_mass.md) checks the free projected vertex against the massive Dirac response at quadratic order in a constant background. The coupled gauge and supersymmetry Ward identities require additional matching. [Martin, §§3.2, 3.4 and 6.1](https://arxiv.org/abs/hep-ph/9709356) · [Overlap identities and mass insertion, Eqs. (12)–(14)](https://arxiv.org/html/2507.16651v1)

## Exact operator counts

Keep arbitrary flavor tensors. The holomorphic count enumerates commuting scalar monomials, before family-basis redefinitions. In degrees two and three the matter-parity-even multiplicities are respectively $1$ and $9+9+9=27$. The odd bilinears $LH_u$ have multiplicity $3$. The odd cubics $LL\bar e,\ LQ\bar d,\ \bar u\bar d\bar d$ have multiplicities $9,27,9$. The weak or color antisymmetry in the first and last cubic imposes the corresponding flavor antisymmetry. [Martin, §§6.1–6.2](https://arxiv.org/abs/hep-ph/9709356)

Let $R$ be the $49$-dimensional complex representation in the table, including all copies. A scalar polynomial of bidegree $(p,p)$ has $p$ commuting scalar factors and $p$ complex-conjugate factors. Its real dimension after imposing Hermiticity equals the complex dimension of the equivariant endomorphisms of $\operatorname{Sym}^pR$. For each inequivalent irreducible component with multiplicity $m$, its multiplicity space contributes $m^2$ real Hermitian coefficients.

| Local scalar operators | $G_6$ | $G_6$ and matter parity |
|---|---:|---:|
| Hermitian masses, $(1,1)$ | 53 | 47 |
| Hermitian quartics, $(2,2)$ | 2,509 | 1,987 |

For example, matter parity separates $L$ from $H_d$ despite their identical gauge representations, giving $5\cdot3^2+2=47$ masses. The calculation verifies both quartic counts by a Weyl character inner product and a highest-weight decomposition of the $1,225$-dimensional symmetric square. These are dimensions of allowed operator spaces. The number of independent matching conditions also depends on the regulator symmetries, Yukawa couplings and field redefinitions. [Exact replay](invariants.py)
