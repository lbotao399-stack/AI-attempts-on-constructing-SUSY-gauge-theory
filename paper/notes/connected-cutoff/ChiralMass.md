# The chiral source and the comparison vacuum

At regular links let $C$ be the charge matrix, $D$ the overlap and
$D_m=mI+(1-m)D$. Write $P_U(m)$ for the oriented gluino integral,
normalized at $D_m=I$. The identities below do not divide by $P_U(0)$.

## One insertion and all orders

[BilinearMass](BilinearMass.lean) proves the Euler identity by
differentiating a rescaling of all $12N^4$ Grassmann coordinates.
The two subtracted chiral bilinears summed over sites and divided
by two give $\frac12\lambda^T C\lambda-6N^4$.
[MassInsertion](MassInsertion.lean) computes the unnormalized insertion
as $(1-m)P'_U(m)$. Indeed $(1-m)D'_m=I-D_m$.

Use the original auxiliary field $\sigma$ and put
$Q=\frac12\sigma^T C\sigma$. [SigmaMass](SigmaMass.lean) adds $mQ$
to the exponent of the joint integral. For real $m<1$ put
$z=\sqrt{1-m}$. The matrix $T=\operatorname{diag}(z^{-1}I,zI)$
has determinant one and

$$
T^T\begin{pmatrix}
-(1-m)C & C \\ C & C(D-I)
\end{pmatrix}T=
\begin{pmatrix}
-C & C \\ C & C(D_m-I)
\end{pmatrix}.
$$

The shear $\sigma=\xi+\lambda$ diagonalizes the latter form into
$-C$ and $CD_m$. [SigmaCoefficients](SigmaCoefficients.lean)
compares coefficients on this entire interval. Writing $c$ for the
nonzero constant from the auxiliary integral and orientation gives

$$
\operatorname{fiber}_U(Q^j)=j!\,c\,[m^j]P_U(m),
\qquad 0\le j\le 6N^4 .
$$

The product is taken before averaging the auxiliary field. Replacing
each factor by its separate average would discard contractions at
repeated sites.

## Selection and growth

[AxialSelection](AxialSelection.lean) differentiates the continuous
rotation identity. An ordered product of auxiliary chiral bilinears
contributes only if the lattice index equals its total axial charge,
with signs $+2,-2$. With a marked insertion of charge $q$, a nonzero
order-$j$ term requires $\nu=2(j-2\ell)+q$ for some $0\le\ell\le j$.
In the unmarked sector $\nu=4k$ one has

$$
P_U(sm)\le s^{2|k|}P_U(m),\qquad
2|k|P_U(m)\le mP'_U(m)\qquad (0\le s\le 1,\ m\ge0).
$$

[SigmaParity](SigmaParity.lean) and [SigmaLaw](SigmaLaw.lean)
prove vanishing of every odd coefficient on the whole interpolated
Wilson family for the periods and cutoff of the index theorem.
[SigmaGrowth](SigmaGrowth.lean) normalizes the integrated fiber by
its vacuum. On growing lattices with positive vacuum and the above
support conditions, existence of an inverse-power mass satisfying
$2mZ'(m)\le Z(m)$ is equivalent to existence of $b,d,C$ independent
of the lattice and the order such that eventually

$$
|\langle Q^j\rangle|\le j!\,C N^{d+bj}
\quad\text{for every even }0\le j\le 6N^4 .
$$

The sector slope inequality is a lower bound. Neither it nor control
at every fixed order supplies this uniform upper estimate.

## A separate spectral route

[MassLow](MassLow.lean) gives a sufficient probability estimate
on the strip-tilted law reweighted by the positive vacuum at
$m=N^{-(d+3)}$. If the event
$\operatorname{ReTr}(1-D^*D)^{N^{2d}}\le1/2$ has probability at least
$N^{-q}$, the slope test holds at $t=N^{-(d+q+4)}$ for $N\ge8$.
The complement may include exact zero modes.

[MassHolonomy](MassHolonomy.lean) supplies a deterministic region.
If $\|1+T_i^N\|\le1$ for a covariant hop in one direction and
the adjoint plaquette deviations are at most $1/(120N^2)$, then
$D^*D\ge I/(10816N^4)$. For $N\ge50000$ this suffices for the
event with $d=3$. The probability of the region has not been
bounded below by an inverse power on the physical family.

## Signed site products

[SigmaSites.lean](SigmaSites.lean) proves the complete ordered site
expansion of the auxiliary mass source. With the existing spin order the
two summands at $x$ are

$$
F_{x,+}=\sum_{a=0}^2\sigma_{x,0,a}\sigma_{x,1,a},\qquad
F_{x,-}=-\sum_{a=0}^2\sigma_{x,2,a}\sigma_{x,3,a}.
$$

Each equals half of the corresponding plain bilinear. Expand the power
inside the fiber integral. In every ordered tuple, repeated sites and
coincident contacts are retained. Write $Z$ for the mass partition
and use its massless value as denominator for the signed expectations.
If the absolute value of each such normalized expectation of a product
of $j$ pairs is at most $K(Aj)^j$ for $1\le j\le 6N^4$, then

$$
0\le\frac{[m^j] Z(m)}{Z(0)}
\le K(2N^4 A)^j\frac{j^j}{j!}
\le K(2N^4 A\exp(1))^j .
$$

[SharpSites.lean](SharpSites.lean) applies this to the massless sharp
action and its massive comparisons. If $N\ge2$, $0<t\le1/2000$,
$0\le K\le N$ and $0\le2 A\exp(1)\le N$, the site bound gives
$Z(N^{-7})/Z(0)\le2$. Establishing the stated bound on the actual
ordered products remains open.

## Separated physical insertions

At a fixed gauge field let $D$ denote the overlap operator with the
specified cut. Use the same auxiliary Gaussian as in
`Paper.fiber_bilinear`. [ShearPair.lean](ShearPair.lean) proves the
one-pair formula in the presence of a preceding polynomial $Y$. Its
derivatives in the auxiliary variables on the two relevant rows of $C$
must vanish. Write $\langle\cdot\rangle$ for the unnormalized Berezin
integral with block kernel $(-C)\oplus(CD)$. The exact sign is

$$
\langle Y(\xi_p+\lambda_p)(\xi_q+\lambda_q)\rangle
=\langle Y\lambda_p\lambda_q\rangle
+C_{qp}\langle Y\rangle .
$$

The two mixed terms vanish by Gaussian integration by parts. In the
term with two auxiliary variables the derivative of $Y\xi_p$ contributes
$Y$ at the index $p$. The reversed order $qp$ in the contraction is
essential. For either chirality the spin and color sum of this term is
$-6\langle Y\rangle$.

[ShearSupport.lean](ShearSupport.lean) verifies the derivative condition
for all the other insertions at distinct sites and any polynomial in
the physical variables. [ShearWord.lean](ShearWord.lean) removes the
auxiliary field one site at a time. Each physical bilinear is even, so
moving it past the other factors gives no additional sign. The auxiliary
vacuum integral enters once for the whole word. It is nonzero and
independent of the gauge field. At a regular background the physical
Berezin integral can therefore be nonzero only when

$$
\operatorname{latticeIndex}=2\sum_j
\begin{cases}
1 & u_j=\mathrm{true},\\
-1 & u_j=\mathrm{false}.
\end{cases}
$$

This selection rule is for separated sites. Contact terms in the
auxiliary mass expansion above remain in place.

## Odd orders of the renormalized bilinears

[OddPhysical.lean](OddPhysical.lean) obtains distinct sites from
`Paper.TimeOrdered` whenever the sampled test is nonzero. The index
theorem supplies $B_0$ and, for each $B\ge B_0$, a positive admissibility
radius on lattices of side $M\cdot2\cdot B$ for every $M$.
Within this radius the index is divisible by four. For odd order the
charge sum is odd and the physical insertion vanishes pointwise on the
support of the gauge law. [OddMixture.lean](OddMixture.lean) expands
the mixing matrix without reordering the word. Either bilinear can mix
with the other. The statistics condition in the target excludes mixing
with the fermionic fields.

[OddComparison.lean](OddComparison.lean) takes a single smooth
`unitBump` inside that radius. For all positive sharp thresholds up to
the chosen radius (also bounded by $1/2000$), both correlations and the
entire centered comparison integral vanish at every finite cutoff,
even for different mixing matrices and different couplings. The proof
does not divide by a background-dependent Pfaffian. It says nothing
about vanishing of even bilinear correlations or the general mixed
supercurrent products.

## Statistics and the connected expansion

[StatisticsSelection.lean](StatisticsSelection.lean) counts the
fermionic letters $F_{\rho\sigma}\lambda_\alpha$ in the actual ordered
word. If this count is odd, the product changes sign under
$\lambda\mapsto-\lambda$. The Gaussian and the Berezin measure stay
fixed, so the integrand is zero at each gauge field, including singular
backgrounds and coincident sites. This argument needs no restriction
on the test function. With the chiral result it proves the full
one-point comparison for the target.

For products of single-site test functions $u_i$, require that two
distinct $u_i$ never be nonzero at the same position. Also require
the regularity and index property on the support of the gauge weight,
as supplied by `supported_index_four` for sufficiently small support.
[MomentSelection.lean](MomentSelection.lean) proves the two selection
rules on each increasing subword.

In the connected recursion an odd total charge forces at least one
block of odd charge. Applying the recursion to that smaller block
removes the entire term. The parity used for this argument is separate
from the Koszul sign. [ConnectedSector.lean](ConnectedSector.lean)
proves this for any additive charge on the ordered set of positions.

[ConnectedPhysical.lean](ConnectedPhysical.lean) applies the argument
to a mixed moment. In its exact partition expansion every surviving
block has at least two letters and an even number of fermionic letters.
A block containing only bilinears also has even length. This last
condition concerns the subword of that block, regardless of the other
blocks in the partition. For example a block with two fermionic
letters and one bilinear still needs an estimate. Every retained term
uses the original sign in `Paper.OrderedCumulants.sign`.
