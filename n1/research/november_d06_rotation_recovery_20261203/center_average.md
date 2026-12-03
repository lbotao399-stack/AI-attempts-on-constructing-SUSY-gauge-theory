# Separated scalar mass pairs with a rotation-invariant center integral

Fix the original isotropic SU(2) Wilson gauge action at nonnegative Wilson coupling, with one adjoint Wilson–Majorana field, periodic space and antiperiodic time. Take isotropic spacing $a$ and $0<\kappa<1/6$, so $m=(2\kappa)^{-1}-4>-1$. Each scalar insertion $M_x$ is defined by differentiating the canonical site mass $D_W+\sum_x s_x\Pi_x$ in the original Pfaffian. This fixes the sign and the Majorana factor of one half. Allow independent homogeneous scalar normalizations in the two slots,
$$
 O_i(x)=z_i a^{-3}M_x+b_i\mathbf1,\qquad
 B_i=|z_i|a^{-3}\frac{6}{1+m}+|b_i|.
$$
The complex coefficients $z_i,b_i$ may depend on every regulator parameter. A chosen renormalization prescription with additional operators needs bounds for those operators too. The central spin element acts trivially on this even scalar pair.

## Thermal bound before rotating

The exact canonical one-slice factor is $E\det b\,\Gamma(b^{-1})E^\dagger$, with $b=(1+m)I+W_s$, $W_s\ge0$ and pairing $E$ independent of the mass. In the complementary-occupation representation, local mass marks replace the middle factor by the exterior powers of $b+\sum_x s_x\Pi_x$, up to the fixed transpose on the dual. Factoring out $b^{1/2}$ on each side gives the relative middle operator $\Gamma(I+\sum_x s_x H_x)$, where $H_x=b^{-1/2}\Pi_x b^{-1/2}\ge0$ up to the same dual identification. The canonical site fiber has rank six, hence $\operatorname{Tr}H_x\le c=6/(1+m)$. This extends the cited narrow-mass arbitrary-cut scalar argument to $m>-1$ using its precise lower bound on $b$. [Canonical transfer, equations (1)–(2)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/stage45_curved_20261124/mass/wilson_mass_normalization.md#L12-L49), [full same-slice coefficient proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/shaoyang-verified-evidence-20261126/C14/c14_complete_antipodal_mass_source_subalgebra.md#L5-L15).

Expand each $H_x=\sum_j v_{xj}v_{xj}^*$. In each exterior degree the coefficient of distinct rank-one tags is exterior multiplication by their wedge composed with its adjoint, by exterior Cauchy–Binet. Its norm is at most the product of their squared norms. Summing over the selected tags gives
$$
 \big\|[s^\nu]\Gamma(I+\sum s_x H_x)\big\|\le\prod_x c^{\nu_x}/\nu_x!.
$$
Differentiation restores the factorial. Two derivatives on the same slice therefore cost at most $c^2$, including coincident sites and the full contact. For distinct slices the amplitude with the two relative operators $Q_i$ is $\operatorname{Tr}(Q_1 S^\ell Q_2 S^{N_t-\ell})$ on the physical transfer space, with $S=JJ^*\ge0$. Schatten Hölder costs $\|Q_1\|\|Q_2\|\operatorname{Tr}S^{N_t}$ for $1\le\ell<N_t$. A single marked slice uses $\operatorname{Tr}(Q S^{N_t})$. The site projectors act identically in color, and the mass sources have even fermion parity. The antiperiodic seam gives the ordinary Gauss-projected trace. The denominator is exactly the unmarked trace up to the same source-independent convention. Discrete translations, including time translations across the seam for these even insertions, now give
$$
 C_a(r)=\langle O_1(x)O_2(x+r)\rangle,\qquad |C_a(r)|\le B_1 B_2.
$$
This is a bound on the fully integrated signed functional, uniform in volume and nonnegative Wilson coupling. [Arbitrary-cut trace and seam](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/496b64b7c802cf87e13431a8b22630ea45a352a2/n1/research/shaoyang-verified-evidence-20261126/C14/c14_scalar_arbitrary_thermal_slices.md#L5-L24).

## Center integral and finite-cutoff defect

Let $F\in C_c^\infty(\mathbb R^4\times\mathbb R^4)$, with both argument projections in the ball $B_R(0)$ of a lifted torus chart. Take each physical period strictly greater than $2R$. Write $F_r(u)=F(u,u+r)$ and $H(r)=\int F_r(u)\,du$. For $Q\in SO(4)$ set $F^Q(x,y)=F(Q^{-1}x,Q^{-1}y)$. Both balls are preserved. Suppose $H(Q^{-1}r)=H(r)$ for every $r$. For all proper rotations simultaneously it suffices that $H$ be radial, including zero. The physical Schwinger pairing with its eight-dimensional volume weight is
$$
 W_a(F)=a^4\sum_{r\in a\mathbb Z^4} C_a(r\bmod L)
                      \ a^4\sum_{u\in a\mathbb Z^4}F_r(u),
$$
where $L$ is the torus period lattice. Each ordered pair in the support has a unique lift in each slot. Displacements in the lift that have the same torus class still appear with their own smearing weights.

For integer $s>2$ put $D_s=\sup_r\int|(-\Delta_u)^s F_r(u)|\,du$ and $E_s=\sum_{k\in\mathbb Z^4\setminus\{0\}}|k|^{-2s}$. The $u$ derivative differentiates both arguments. Poisson summation in $u$ and integration by parts give
$$
 \left|a^4\sum_u F_r(u)-H(r)\right|\le (a/2\pi)^{2s} E_s D_s .
$$
For $F^Q$ the integrated term is $H(Q^{-1}r)$, with unchanged $D_s$ by orthogonality. Both remainders vanish outside $|r|\le2R$, where the lattice count with its $a^4$ weight is at most $(4R+a)^4$. Subtraction yields
$$
 \boxed{\left|W_a(F^Q)-W_a(F)\right|
 \le 2 B_1 B_2(4R+a)^4(a/2\pi)^{2s}E_s D_s.}
$$
The proof keeps the possibly anisotropic thermal kernel $C_a$ and rotates only the compact source. If $B_1 B_2=O(a^{-p})$ for a fixed $p$, choosing $2s>p+N$ gives $O(a^N)$ for every fixed $N$, uniformly over rotations and all admitted physical periods. Applying this rate to proposed physical normalization coefficients requires checking their growth. No volume limit enters.

A separated example is $F(x,y)=g(x)h(|y-x|^2)$, where $h$ is smooth and supported in a compact interval of strictly positive squared distances, and $g$ is nonradial and compact smooth. Here $H(r)=h(|r|^2)\int g$. Another family has zero center integral, $F=(v\cdot(\partial_x+\partial_y))G$ with $G$ smooth, compactly supported away from the diagonal. These are nontrivial functions but their relative center integral is blind to angular structure. For general $F$ the exact additional term before bounding the center errors is
$$
 a^4\sum_r C_a(r\bmod L)\,[H(Q^{-1}r)-H(r)].
$$
Its control for unrestricted $H$, in all physical channels with the prescribed source mixing, remains open.

## Exact nonzero cubature check

Take $a=1$ and $g(x)=x_1^4\chi(|x|^2)$ with $\chi$ smooth, equal to one at 1 and supported below 2. Only the unit lattice shell contributes. For the plane rotation with first inverse row $(3,4,0,0)/5$, the two center sums are $2$ and $674/625$, an exact difference of $576/625$ despite equal center integrals. With the separated example above this difference multiplies $h(|r|^2)$ at each displacement. The example makes no claim about the value of the signed relative kernel. The executed rational check for the shell is below.

```python
from fractions import Fraction as Q
from itertools import product

dirs = [x for x in product(range(-1, 2), repeat=4) if sum(t*t for t in x) == 1]
left = sum(x[0]**4 for x in dirs)
right = sum(((3*x[0] + 4*x[1])*Q(1, 5))**4 for x in dirs)
assert (left, right, left - right) == (2, Q(674, 625), Q(576, 625))
```
