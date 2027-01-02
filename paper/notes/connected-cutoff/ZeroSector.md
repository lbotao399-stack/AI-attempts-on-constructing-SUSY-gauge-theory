# A lower bound for the probability of zero lattice index

## Result and scope

[WilsonSector.lean](WilsonSector.lean) proves the following finite-volume
statement for the Wilson law with the reflection strip weight. Take the
actual `stripLaw` with heat time $8\log^2 N$ and order
$\lceil3072\log^2 N\rceil$. At the opposite cut this is exactly
`stripPath` at parameter one. Denote the resulting measure by $\mu$.
Write $P_U(m)$ for the real oriented Pfaffian of the massive overlap,
$Z(m)=\int P_U(m)\,d\mu$, and $\nu$ for the lattice index.
For even $N\ge393372$, an allowed Wilson cutoff, any real coupling,
$0<m<1$ and integer $b\ge0$ such that
$$
 2/m\le N^b,\qquad b+14\le\log N ,
$$
the result is
$$
 \frac{\int_{\nu=0}P_U(m)\,d\mu}{Z(m)}
 \ge \frac{1}{12N^4+2}.
$$
The proof uses positivity of the finite-volume zero-mass partition,
with no size-dependent lower bound on it. It does not assume a gap
for the physical theory or invertibility of the massless overlap.
The measure in the theorem contains the strip. Removing that weight
from the reflection form remains a separate problem.

## Angular mass and the Fourier sum

[AxialPhase.lean](AxialPhase.lean) rotates the auxiliary field by
$\theta/2$. The two generators in each oriented charge pair carry
the same chirality. At the independent conjugate sources
$z=m e^{i\theta}$ and $\bar z$ the normalized doubled integral is
$$
 F_U(\theta)=e^{i\theta\nu/2}P_U(m).
$$
This is an identity of complex amplitudes, including their phase.
The complex mass extension follows by polynomial identity.

Put $K=6N^4$ and $L=K+1$. Since $P_U(1)=1$, at least one coefficient
of degree $j\le K$ is nonzero. The axial support identity gives
$\nu/2=j-2l$ for some $0\le l\le j$. Thus $\nu/2$ is an integer
strictly between $-L$ and $L$. [AxialProjector.lean](AxialProjector.lean)
and [AxialSector.lean](AxialSector.lean) prove
$$
 \sum_{n=0}^{L-1}F_U(2\pi n/L)
 =L\,\mathbf 1_{\nu=0} P_U(m)
$$
and its integrated real part. There is no aliasing of a nonzero index.

## Eliminating the auxiliary variable

Write $D$ for the overlap, $C$ for the charge matrix, $R$ for the
diagonal matrix with values $z,\bar z$ on the two chiralities,
$T=R(1-R)^{-1}$, and $c=|1-z|$. In [TwistedElimination.lean](TwistedElimination.lean)
the first member of each ordered charge pair is rescaled by its
entry of $1-R$, the other by one. The resulting diagonal matrix $L_0$
satisfies $L_0^t C L_0=C(1-R)$ and $\det L_0=c^K$. The change of
variables is
$$
 Q=\begin{pmatrix} L_0^{-1}&(1-R)^{-1}\\0&1\end{pmatrix},\qquad
 Q^t\begin{pmatrix} C(R-1)&C\\ C&C(D-1)\end{pmatrix}Q
 =\begin{pmatrix}-C&0\\0&C(D+T)\end{pmatrix}.
$$
[TwistedReading.lean](TwistedReading.lean) carries the determinant
through the Berezin substitution and removes the first Gaussian.
The result is $c^K$ times the physical amplitude with insertion
$\exp(\lambda^t CT\lambda/2)$.

## Uniform estimate at every angle

[TwistedGram.lean](TwistedGram.lean) uses
$D+D^*=2D^*D$, $D^*\gamma_5=\gamma_5D$ and $R^*R=m^2I$ to give
$$
 c^2(D+T)^*(D+T)
 =[D+R(1-D)]^*[D+R(1-D)]
 =m^2I+(1-m^2)D^*D=D_m^*D_m .
$$
[TwistedMinor.lean](TwistedMinor.lean) applies this to all principal
grades. For a generator word of length $h$, the absolute normalized
Berezin reading of the shifted Gaussian times that word, including
the $c^K$ factor, is at most $(\sqrt{m/2})^{-h} P_U(m)$.
This pays the cost of two generators per error insertion.

[TwistHeat.lean](TwistHeat.lean) combines the resulting exponential
remainder with the trace correction. [TwistLaw.lean](TwistLaw.lean)
integrates the comparison at the same mass. With $p=5$, the angular
error is bounded by
$$
 \varepsilon Z(m),\qquad
 \varepsilon=\exp(196686/N^6)-1,\qquad 2K\varepsilon\le1.
$$
[TwistedPlane.lean](TwistedPlane.lean) restores the subtracted six
in each bilinear before exponentiation. Reflection exchanges the
two chiralities and conjugates their coefficients. The two even
half-lattice exponentials therefore form an exact reflected pair.
The crossing theorem gives a nonnegative thermal integral. Its
vacuum denominator is strictly positive.

The angle zero contributes exactly $Z(m)$ to the projected sum.
The other $K$ terms each contribute at least $-\varepsilon Z(m)$
in real part. Dividing by $L Z(m)$ gives the claimed estimate.

## What is still needed for the mass ratio

[SectorSlope.lean](SectorSlope.lean) takes $m=N^{-(d+3)}$ and
$\log N\ge d+18$ under the same side and parity restrictions.
The zero-index probability is at least $N^{-5}$.
Suppose an event inside this sector carries at least $N^{-q}$ of
its massive weight and obeys
$$
 \operatorname{Tr}(1-D^*D)^{N^{2d}}\le 1/2
$$
almost everywhere. The proof also accepts any event with this
absolute mass lower bound in units of the zero-index weight.
The [low-mode estimate](MassLow.lean) then gives, at $t=N^{-(d+q+9)}$,
$$
 Z(t)/Z(0)\le 2,\qquad Z(\zeta)\ne0\quad(|\zeta|<t).
$$
The event estimate remains open. Opposite chiralities can have small
singular values in pairs even at zero index. The index projection
by itself does not control those pairs.

## Uniform comparison of individual sectors

The following strengthens the power estimate at the opposite cut.
Keep all the hypotheses in the first section. Write $Z_{2k}(m)$ for
the unnormalized contribution at $\nu=2k$ and $A(m)$ for the zero sector.
[SectorWilson.lean](SectorWilson.lean) proves
$$
 Z_{2k}(m)\le (1+28/N) A(m) \qquad (|k|\le 6N^4),
 \qquad
 Z(sm)\le\left(1+\frac{4s}{1-s}\right)A(m) \quad (0\le s<1).
$$
In particular $Z(m/2)\le5A(m)$ without an event hypothesis.

[ChargeSector.lean](ChargeSector.lean) uses $2K+1$ angles. Multiplying by
$e^{-ik\theta}$ shifts the integer frequencies into $[-2K,2K]$,
so the grid resolves both signs. Let $y$ be the integrated angular
amplitude and $x$ its nonnegative thermal comparison. Then
$$
 |y|\le x+|x-y|\le\operatorname{Re}y+2\varepsilon Z(m).
$$
Taking the absolute value of a Fourier coefficient, summing this
inequality and applying the unshifted projector gives
[SectorDominance.lean](SectorDominance.lean)'s bound
$Z_{2k}(m)\le A(m)+2\varepsilon Z(m)$. The probability estimate
and $2(12N^4+2)\varepsilon\le28/N$ yield the first inequality.
[SectorScale.lean](SectorScale.lean) proves the pointwise bound
$P_U(sm)\le s^{|k|} P_U(m)$ from coefficient support. Summing the
positive and negative frequencies costs at most
$4\sum_{j\ge1}s^j$ times the neutral mass.

## Improved conditional radius

[NeutralTail.lean](NeutralTail.lean) uses the vanishing linear term
at zero index to prove $A(sm)\le Z(0)+s^2 A(m)$.
[NeutralRatio.lean](NeutralRatio.lean) assumes the same low-count
event with threshold $1/2$ at an order $k$ satisfying
$24 N^4 k m^2\le1$, with massive weight at least $8 s^2 A(m)$.
Integration of the clipped low count gives
$$
 4s^2 A(m)\le 2Z(0),\qquad A(sm)\le\tfrac32 Z(0).
$$
Apply the sector comparison at mass $sm$, which must satisfy the stated
thermal schedule, and decrease the mass once more by a factor of 16.
For $t=sm/16$ one obtains
$$
 Z(t)\le(1+4/15)A(sm)\le\tfrac{19}{10}Z(0),
 \qquad
 \operatorname{Re}Z(\zeta)\ge Z(0)/10\quad (|\zeta|\le t).
$$
The last inequality follows by bounding the absolute sum of all
nonconstant coefficients on the closed disk by $Z(t)-Z(0)$.

[NeutralPower.lean](NeutralPower.lean) specializes this to
$m=N^{-(d+3)}$, $k=N^{2d}$, an event weight of at least $N^{-q} A(m)$
and $\log N\ge d+\lceil q/2\rceil+18$. It proves both estimates with
$$
 t=\frac{m}{64 N^{\lceil q/2\rceil}}.
$$
The event is still needed. The improvement removes the loss from
counting topological sectors and halves the exponent paid for the
conditional probability.
