# The local current integrals on the physical core

## Both chiralities

Use the [selected representation](vacuum_choice.md).
Write $H,\mathbf P,\Omega$ for its energy, momenta and
vacuum, $D=1+H$, $\mathcal D_\infty=\bigcap_{j\ge1}D(H^j)$
and $\mathcal D_{\rm loc}$ for the span of compact smooth
real-time polynomial words on $\Omega$, with the whole
tensor invariant. It is an energy graph core of every
order by [the fibre proof](vacuum_fibres.md). Its
construction uses local cyclicity. The algebra and
vacuum properties of the limiting integrals are to
be checked separately.

Use the continued Euclidean components, so
$\partial_4=i\partial_t$. Write $\alpha=1,2$ and
$\dot\alpha=\dot1,\dot2$ for the two spin frames,
$S=(C\gamma_4)_{+\,-}$ for the matrix from opposite
chiral rows. Put $\mathcal Q_\alpha=\sqrt2 Q_\alpha$,
$\overline{\mathcal Q}_{\dot\alpha}=\sqrt2\bar Q_{\dot\alpha}$
for the *enclosing* rows fixed by
[the physical calibration](current.md). Their currents
are $\mathcal J_{\mu\alpha}$ and
$\overline{\mathcal J}_{\mu\dot\alpha}$ there.

Take $u(s)=\exp(-1/s)$ on $s>0$ and zero otherwise.
For the spatial coordinate $y$ choose
$$
 \chi(y)=\frac{u(4-|y|^2)}
                  {u(4-|y|^2)+u(|y|^2-1)},\qquad
 \chi_R(y)=\chi(y/R).
$$
More generally allow any real compact smooth $\chi$
equal to one on the unit ball. For a complex smooth
$\eta$ supported in $[-\tau,\tau]$ of integral one set
$$
 \begin{aligned}
 X_\alpha(R,\eta)&=
          \mathcal J_{4\alpha}(\eta\otimes\chi_R),\\
 \bar X_{\dot\alpha}(R,\eta)&=
          \overline{\mathcal J}_{4\dot\alpha}(\eta\otimes\chi_R).
 \end{aligned}                                                     \tag{1}
$$
Smearing integrates against $dt\,d^3y$. The bar on
the second row labels chirality. The time test is
the same there. For either localized operator $X$,
an integer $s$ above the finitely many exponents of
[the point estimates](operators.md) gives
$$
 \|D^k X(R,\eta)v\|\le C_k R^3\|\chi\|_1
       \sum_{\substack{0\le j\le k+s\\\mathrm{time\ derivatives}}}
             \|\partial_t^j\eta\|_1\,\|D^{k+2s}v\| .               \tag{2}
$$
Both spaces above are invariant. For the adjoint of
$X_\alpha$ on smooth vectors the form partner there is
$$
       -\sum_{\substack{\dot\beta\\\mathrm{dotted\ frame}}}
                  S_{\alpha\dot\beta}\bar X_{\dot\beta}(R,\bar\eta).
$$
This follows by inserting the reflected single point
between two heats in the physical inner product,
using the minus sign of its time index, then moving
to smooth time tests by [the boundary construction](locality.md).
The opposite formula uses the inverse spin map.
Thus both operators are closable at finite radius.

## An identity in the interior

For a homogeneous compact word $A$ supported in
$|t|+|\mathbf x|<b$ and $R>2b+\tau$, each localized
row and its enclosing row $T$ satisfy
$$
                    [X(R,\eta),A\}=[T,A\}
                    \quad\text{on }\mathcal D_\infty .             \tag{3}
$$
The bracket subtracts the reversed order times
$(-1)^{|A|}$ for the odd rows. This calculation
also applies with an even conserved insertion and
its ordinary commutator. Use a single letter first,
working in the open frame of the chosen fibre when
the letter has free component indices. Restriction
comes after the graded product rule.

Here is the [cap calculation](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/7f715f686954d99f6fac0ac55de252bb826c5425/n1/su3/proofs/plateau.md)
with the required domain justification. Write $O(w,g)$
for the letter at Euclidean time $w$ smeared in the
spatial ball of radius $b$. Call the chosen current
$J$ in this paragraph. With external heat margins
$3\delta$ consider complex Euclidean times $z,w$
with $|\Re z|,|\Re w|<\delta$. Take the pairings
of $J_4(z,\chi_R) O(w,g)$ for $\Re z<\Re w$ and of
$(-1)^{|O|}O(w,g)J_4(z,\chi_R)$ for $\Re z>\Re w$,
denoted by $F_<,F_>$. Differentiate in $z$. By
[the separated identity](separated_current.md)
and spatial integration by parts the derivatives
$S_<,S_>$ have $J_4$ replaced by
$\sum_{j=1,\ \mathrm{spatial\ axes}}^3 J_j(z,\partial_j\chi_R)$.
In the even case omit the odd sign. The two derivatives
have equal distributional boundary values on the
seam $\Re(z-w)=0$ for $|\Im(z-w)|<R-b$, by spacelike
exchange. The common real translation transfers
heat between the exterior vectors.

For precision, in the variable $z-w$ the boundary
values have uniform finite distribution order on
compact intervals. A smooth time pairing supplies
arbitrary inverse powers of the intervening energy,
by the increment Fourier argument of [locality](locality.md).
Derivatives on the exterior energies cost finite
powers absorbed by the spare heat. The same holds
holomorphically in $w$ in a smaller strip. Gluing
the two derivative functions as distributions across
the seam, their Cauchy–Riemann derivative is the
jump, hence zero. Convolve locally with smooth radial
approximate identities. The holomorphic convolutions
agree on common smaller discs by applying the mean
value property to their double convolution in both
orders. This gives one holomorphic derivative $S$
on the band locally around the seam. Its primitives
extend $F_<,F_>$ with a difference independent of $z$.

For real $z<w<z'$ in this strip the difference is
$$
     F_<(z,w)-F_>(z',w)+\int_z^{z'}S(v,w)\,dv
                        =\langle [T,O\}(w,g)\rangle_{\rm ext}.     \tag{4}
$$
Indeed use the spatial plateau times a smoothed
indicator of $(z,z')$ in [the enclosing action](plateaux.md).
The derivative at the two caps gives plus and minus.
The side is separated spatially even at equal time.
The right side is the single variation identified
by (3) of [locality](locality.md). The equality of
heated operators passes through (2) of
[the fibre proof](vacuum_fibres.md) with smoothed
caps, then by the strict gaps for the cap limits.
For the side start with strictly ordered exterior
vectors. The Euclidean density on this side is
continuous also at equal time by rotation away from
coincidences and agrees with $S$ by continuation.
Such exterior vectors with extra heat are graph
total by dense heat range. This proves (4) in the
matrix elements needed here.

Continue $w$ first at fixed difference and then take
$z=-it_1,w=-it_2$ within the indicated band. The
boundary jump of the original two products is
therefore the same variation. Smearing in $t_1$
contributes exactly $\int\eta=1$ on that side.
Smear in $|t_2|<b$, use tensor approximation for
general compact tests with the strict margin and
pass from the graph cores by (2) and the enclosing
row estimate. The graded product rule now gives
(3) for all local words. No spatial limit was
taken in proving this identity.
