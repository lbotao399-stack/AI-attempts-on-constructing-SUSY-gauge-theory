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
