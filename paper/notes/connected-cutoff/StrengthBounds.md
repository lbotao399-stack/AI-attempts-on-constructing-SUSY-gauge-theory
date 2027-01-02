# A two-point inequality for the physical fermionic fields

[StrengthWilson.lean](StrengthWilson.lean) proves a finite estimate for
the theory in [Paper.Target](../../../formal/overlay/Paper/Target.lean).
Take distinct lattice sites $x,y$. Write $B_s$ for the bilinear with
chirality $s$ and $H_{\rho\sigma\alpha}$ for the strength field with
spin $\alpha$. Here $s$ is true for spins 0 and 1 and false for spins
2 and 3. Choose $s,t$ from $\alpha,\gamma$ respectively. With the
original Wilson expectation one has

$$
4\,|\langle H_{\rho\sigma\alpha}(x) H_{\tau\upsilon\gamma}(y)\rangle|^2
\le |\langle B_s(x) B_t(y)\rangle|.
$$

For $s=t$ the strength reading vanishes. The hypothesis on the law is
regularity and index divisible by four almost everywhere. The theorem
`strength_wilson` obtains these hypotheses for all $N=M\cdot 2\cdot B$
after choosing $B$ sufficiently large and the cutoff support sufficiently
small, uniformly in $M$ and the coupling. There is no lower bound on
a spectral gap. Vanishing of an equal-chirality strength reading does
not force the corresponding bilinear reading to vanish.

## Before integration

Let $A$ denote the oriented physical amplitude at fixed regular links
and $P$ the massless vacuum amplitude. The left and right representatives
of a colour pair are spins $(0,1)$ for true and $(3,2)$ for false.
Let $S$ be the sum over both colours of the squared norms of the
left-left and left-right gluino amplitudes at the specified sites and
chiralities. [ChiralSquares.lean](ChiralSquares.lean) proves

$$
A(B_s(x)) A(B_t(y))-P A(B_s(x)B_t(y))
= 4\begin{cases} S & s=t,\\ -S & s\ne t.\end{cases}
$$

1. [GaussianExchange.lean](GaussianExchange.lean) proves a two-copy
   identity with Grassmann right derivatives. Skew symmetry cancels the
   two slope terms. Its four-letter case is the Pfaffian relation.
   [FiberExchange.lean](FiberExchange.lean) permits arbitrary common
   spectator words.
2. [QuaternionPair.lean](QuaternionPair.lean) supplies the conjugate
   pairs. In [PairSquares.lean](PairSquares.lean) the common spectator
   must be fixed by the real form. Every product of colour pairs works.
3. [PhysicalPair.lean](PhysicalPair.lean) keeps the contact term
   $C_{qp}A(1)$ from the shear. It vanishes at distinct sites.
   [PairDiagonal.lean](PairDiagonal.lean) controls individual colours
   with the same subtraction of 6 per target bilinear.
4. At index divisible by four the single bilinear amplitudes vanish
   by the axial identity. Thus $4S=|P|\,|A(B_s B_t)|$.
   For equal chirality, positivity forces both $S$ and $P A(B_s B_t)$
   to vanish. In particular, the argument covers $P=0$.
5. [PairSpin.lean](PairSpin.lean) covers all spin choices.
   [StrengthPair.lean](StrengthPair.lean) retains the exact SU(2)
   identity $\sum_i |F^i|^2+|\operatorname{tr}U_\square|^2/4=1$.
   [ChiralSpin.lean](ChiralSpin.lean) contracts both colour vectors.
6. [ChiralLaw.lean](ChiralLaw.lean) uses integral Cauchy–Schwarz and
   positivity of the bilinear product.
   [ChiralWilson.lean](ChiralWilson.lean) divides by the integrated
   vacuum. There is no division by $P$ on a single background.

## Smearing and mixing

For two fermionic rows of a parity-preserving matrix $Z$ with absolute
row sums at most $D$, and a time-ordered Schwartz test $f$,
[StrengthSmear.lean](StrengthSmear.lean) proves

$$
|\mathrm{latticeCorrelation}(a,\beta,w,Z,l,f)|^2
\le
\left(\sum_{x:\mathrm{Fin}\,2\to\Lambda}
  |a^8 f(\mathrm{position}_a\circ x)|^2\right)
D^4\frac{\mathrm{massCoeff}(2)}{\mathrm{massPartition}(0)}.
$$

Both mass quantities use the original gauge law and seam. Strict time
order removes coincident sites and the permutation factor.
[StrengthRows.lean](StrengthRows.lean) also gives the local bound before
the sum over sites, retaining a separate majorant for each pair.

To obtain continuum control one still needs the appropriate scaling
of the local correlations and the two mixing rows. This bound gives no
lower bound on either field and does not prove interaction in a vacuum
sector.

## Same-chirality sources and the leading coefficient

Let $F(v)$ be the real part of the normalized fiber with nonnegative
pair sources and spectator list $v$ in [ChiralSource.lean](ChiralSource.lean).
If every pair across $a,b$ has the same chirality,
[ChiralSubset.lean](ChiralSubset.lean) proves

$$
F(a b v) F(v) \le F(a v) F(b v).
$$

The proof increases source coordinates and then takes limits, so it also
applies to zero pivots. [ChiralGrowth.lean](ChiralGrowth.lean) bounds
higher products and finite source increments.
For lattice index $4k$, choose the chirality determined by its sign
(either one at zero). Set its source to zero and the opposite source
to one. By [ChiralCoefficient.lean](ChiralCoefficient.lean) the mass
coefficient of order $2|k|+2j$ equals the sum of the resulting readings
over size-$j$ subsets of that chirality.

At fixed regular links write $a_i$ for the coefficients of the
mass polynomial $P_U$. [MassLeading.lean](MassLeading.lean) also treats
the case of additional exact zero modes. Its first nonzero degree is
$d=2(|k|+r)$ for some nonnegative integer $r$. For $m\ge0$,

$$
j!\,a_{d+2j}a_d^j\le a_d a_{d+2}^j,\qquad
P_U(m)\le m^d a_d\exp(m^2 a_{d+2}/a_d).
$$

Here $a_d>0$ by the choice of degree. The bound does not give an
exponential moment of the ratio after gauge averaging. In particular
a ratio of integrated coefficients cannot replace this pointwise ratio.
