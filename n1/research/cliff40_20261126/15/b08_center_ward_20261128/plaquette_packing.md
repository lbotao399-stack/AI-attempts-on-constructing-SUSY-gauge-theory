# Exact integration of plaquette-disjoint links in the physical Ward integrals

Issue [149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149), cliff40-15, Wilson–Majorana B08.3. Li Botao, human operator. OpenAI Codex, calculation. Input `fc3cbea07da5112a93ab9f8d312625fe4b1859ad`. At lattice side $N$ divisible by three, retain the original six separated rows at $t=N/3$, both shifts of the centered derivative, the oriented vacuum, and the antiperiodic fermion seam. At even $N$ a single integration eliminates exactly $N^4$ of the $4N^4$ original gauge links without expanding the Wilson action. This number is maximal among sets meeting every elementary plaquette at most once. It is $1\,679\,616$ at $N=36$. At odd $N$ the construction below eliminates $(N-2)(N-1)^3$ links, including $2\,030\,264$ at $N=39$.

## Which links to integrate

For a positively oriented bond in direction $i=0,1,2,3$, encode the parities of its initial site by four bits, with coordinate $i$ in bit $i$. Clear that bit. Select the bond precisely when the resulting integer and its direction belong to
$$
\{(2,0),(12,0),(8,1),(5,1),(11,2),(0,2),(6,3),(1,3)\}.
$$
In the parity cube the two candidate $i$ edges in an $ij$ face differ in bit $j$, and the two candidate $j$ edges differ in bit $i$. The four flags sum to one on all $16\binom42=96$ based faces. At even $N$ this includes the periodic seam. Counting incidences gives $6N^4/6=N^4$ selected links and the upper bound. At odd $N$ retain only edges internal to $[0,N-2]^4$ with no wrap. A face crossing a boundary has at most one internal edge. The two selected transverse parity triples per direction give $(N-2)(N-1)^3/4$ edges per direction. [Exact face check](check_plaquette_packing.py)

## Integration with fermions present

Fix every other link. For a selected link the six staples give a quaternion of norm $r\le6$. Their contribution to the Wilson weight is $e^{-6\beta}e^{zw}$, where $z=\beta r$ and $w$ is the longitudinal coordinate of the link along the staple. At zero staple take any frame. Distinct selected links share no plaquette. Their unnormalized integrals therefore use separate tilted Haar factors. Each integrated link contributes the scalar $e^{-6\beta}2I_1(z)/z$, with $2I_1(z)/z=1$ at zero, where $I_j$ is the modified Bessel function. Multiply by the original weights on faces meeting no selected bond.

In the Grassmann integrand expand the two clovers into their original oriented leaves, in their original source order. Each leaf contains at most one selected link. The hopping exponential on a selected link has two spin copies of the adjoint rotation. Its Grassmann coefficients contain exterior powers of each copy. The zeroth and third powers are scalar, the first and second powers have entries quadratic in the unit quaternion. Thus the single-link degree is at most four for the vacuum and at most five with a separated clover. The argument uses the exterior algebra before inversion and applies at singular Wilson matrices. [Spin and single-link degree](reviews/angular_variance.md)

For each selected link replace its local Grassmann polynomial, including its leaf factor when present, by its signed average with the following positive rule.

1. Use the three Gaussian nodes for $e^{zw}\sqrt{1-w^2}\,dw$ on $[-1,1]$, with weights normalized to sum to one.
2. For each node use the twelve unit directions of the regular icosahedron with equal weight in the three coordinates perpendicular to the staple. Put the transverse radius equal to $\sqrt{1-w^2}$.

In the second step all monomials of angular degree at most five have their spherical means. For example the squared and fourth moments of each coordinate are $1/3$ and $1/5$, and the mixed fourth moments are $1/15$. Following the angular mean only even transverse powers remain. The radial integrand after removing the Wilson weight is a polynomial of degree at most five, so the first step is exact. The normalized integral uses 36 values of each local tensor. Multiplication and the final Grassmann integral keep all exterior fermion variables and their original signs. This operation constructs the selected local tensors separately; contracting the remaining lattice still has a cost exponential in its width. The two Ward products require independent exterior histories. The calculation applies to the marginal with the original normalized October transitions integrated out. An observed October history can depend on selected links through its actual transition probabilities.

Replacing each adjoint matrix by its mean before the Grassmann exponential would discard a mixed quartic coefficient. In the staple frame that mean is $(I_3(z)/I_1(z))I$. The trace of the mixed covariance between the two spin copies, with their original hopping factors stripped off, is exactly
$$
3\left[1-\left(\frac{I_3(z)}{I_1(z)}\right)^2\right].
$$
At zero staple the trace is three and a single diagonal rotation coefficient has second moment $1/3$. The covariance persists at every finite stiffness. [Independent derivation and equivalent Fourier integration](reviews/plaquette_packing_scope.md)

## A path bound on the original pure Wilson measure

The four translates by parity masks $0,3,5,6$ partition the bonds at even side. Given $s$ distinct bonds which occur exactly once in an adjoint word and in no other mark, one class contains at least $\lceil s/4\rceil$. Condition on all other links. Replacing the selected rotations, with their original order and orientations, by their conditional means gains one factor at most $6\beta/(6\beta+4)$ per bond. Indeed $I_1-I_3=4I_2/z$ and $I_3/I_2<1$ for $z>0$. The latter ratio is the mean of $w$ against density proportional to $e^{zw}(1-w^2)^{3/2}$. The same norm bound holds for inverse rotations. For a closed word the unnormalized color trace has norm bound three times the resulting product. For odd $N$, averaging torus translates captures at least
$$
\left\lceil \frac{(N-2)(N-1)^3}{4N^4}\,s\right\rceil
$$
singleton bonds. This estimate applies termwise when the stated singleton condition holds. The full signed mass integral still includes the other Grassmann terms and all remaining gauge integrations. [Original straight-line estimate](mass_coefficients.md) · [Physical small-action exclusion](small_action_exclusion.md)
