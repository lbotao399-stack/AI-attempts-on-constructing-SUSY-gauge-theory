# The two-site descent on the corrected family by a closed finite image

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E15.2 and E16.2. Li Botao, operator.
OpenAI Codex GPT-6 /root, 1 January 2027.
Input main **c0acad9ce14bbab6b79b84128e6fcccfd19fa138**.

Use the [common selection and assumptions](corrected_ward_sources_jan01.md).
In particular all fields below belong to the same massless four-AP adjoint
Majorana overlap law on periodic SU(2) links with trivial imposed center,
original signed division and saturation terms, cutoff first, selected
periods next, at the selected couplings with $e=0$. The magnetic functional
will only be used through the scalar equality already obtained on this law.

**Result.** On this carrier the inputs to [odd curl (8)](../mass_gap_20261227/gap_curl_locality_dec27.md)
follow from [Energy](corrected_ward_energy_jan01.md),
[Ring](corrected_ward_ring_jan01.md) and
[the separated pair](corrected_ward_nonvanishing_jan01.md). We give a
cutoff identity with a vanishing error and take a closed finite-dimensional
image. This replaces the finite-part step in
[Descent §2](../mass_gap_20261227/gap_separated_descent_dec27.md).
It avoids having to assign any individual value at zero to divergent
Wilson coefficients or to their radial integrals. In particular it
does not commute a choice of finite part with sector disintegration.
All constants below may depend on the specified finite list. There is
no lower bound on the energy of an excitation.

## 1. The exact differentials and the angular equation before collision

Use Descent (1)–(2) in its spin frames. Write $q=\bar{\mathsf Q}_-$,
$q'=\bar{\mathsf Q}_+$, $\varphi=\mathsf M_+$ and $R$ for the axial field.
The mixed bracket has coefficient $\mathfrak c$ and the axial
coefficient is $\bar r$. With $\Lambda_\beta=\mathsf Q_\beta\varphi$,
[Algebra (13), (17), (33)](overlap_supercharge_algebra_dec25.md)
gives $q\Lambda_\beta=\mathfrak c\,\partial_{\beta-}\varphi$ and
$$
\begin{aligned}
 qq'R_{\beta\dot\beta}
 &=-\frac{2\bar r\mathfrak c}{3}
    (\epsilon_{+\dot\beta}\partial_{\beta-}
     +\epsilon_{-\dot\beta}\partial_{\beta+})\varphi
   +\frac{4\bar r\mathfrak c}{3}\epsilon_{+\dot\beta}\partial_{\beta-}\varphi\\
 &=-\frac{2\bar r\mathfrak c}{3}\epsilon_{-+}\partial_{\beta\dot\beta}\varphi,\\
 q'R_{\beta-}-qR_{\beta+}
 &=(-2+8/3)\bar r\epsilon_{+-}\Lambda_\beta
   =-\frac{2\bar r}{3}\epsilon_{-+}\Lambda_\beta.
\end{aligned}
$$
Thus $a_\mu=-3q'R_\mu/(2\bar r\mathfrak c\epsilon_{-+})$ obeys
$q a_\mu=\partial_\mu\varphi$. For the primitive $b_{\nu\mu}$ of
$\partial_\nu a_\mu-\partial_\mu a_\nu$ use the mixed component
$\mathfrak c^{-1}\mathsf Q_\beta a_\mu+
3\partial_\mu R_{\beta+}/(2\bar r\mathfrak c\epsilon_{-+})$ for
$\nu=\beta-$, antisymmetrizing with $1/2$ when both slots are minus.
Indeed its variation is
$\partial_{\beta-}a_\mu-\mathfrak c^{-1}\partial_\mu\Lambda_\beta+
3\partial_\mu qR_{\beta+}/(2\bar r\mathfrak c\epsilon_{-+})
=\partial_{\beta-}a_\mu-\partial_\mu a_{\beta-}$.
For $1+,2+$ use precisely the corrected $B_*$ with $qB_*=C$.
These are the original variations beside separated words, prior to
numerical contact removal.

Set $x_1=X+rw/2,\ x_2=X-rw/2$ and use subscripts 1 and 2 for the
two positions. For $r>0$ and Euclidean $|w|=1$ define
$\Phi_r=\varphi_1\varphi_2$ and
$U_\mu=a_{1,\mu}\varphi_2+\varphi_1a_{2,\mu}$. Then
$qU_\mu=\partial_\mu\Phi_r$ for the center derivative. For a displacement
$(d_1,d_2)$ take $V,Z'_\mu$ as in Descent (4),
$$
\begin{aligned}
 V&=a_{1,d_1}\varphi_2+\varphi_1a_{2,d_2},\\
 Z'_\mu&=b_{1,d_1\mu}\varphi_2+\varphi_1 b_{2,d_2\mu}
            +a_{1,d_1}a_{2,\mu}+a_{2,d_2}a_{1,\mu}.
\end{aligned}
$$
The last two variations are
$(\partial_{d_1}\varphi_1)a_{2,\mu}-a_{1,d_1}\partial_\mu\varphi_2$
and
$(\partial_{d_2}\varphi_2)a_{1,\mu}-a_{2,d_2}\partial_\mu\varphi_1$.
The two negative terms cancel the cross terms of $\partial_\mu V$.
The two $b$ variations cancel its same-site derivatives of $a$,
leaving the displacement derivative $\delta U_\mu=\partial_\mu V+qZ'_\mu$.
The order in the last odd product matters.

Write a superscript “loc” for the *whole* common coefficient of a word
at separation $r$, including its A expectation times $1$. Use
[Energy (20)](overlap_schedule_expansion_operators_dec27.md) with
the full finite tensor roster at each of the following orders.
The powers in the last column are those of the remainder for a unit
angular tangent or a logarithmic radial displacement. Take
$\varepsilon'=1/10$.

| Word | Sum of field weights | Order | Powers of $r$ |
| --- | --- | --- | --- |
| $\Phi_r$ | $6$ | $6$ | $9/10$ |
| $U_\mu$ | $13/2$ | $13/2$ | $9/10$ |
| $V$ | $13/2$ | $13/2$ | $19/10$ |
| $Z'_\mu$ | $7$ | $7$ | $19/10$ |

In the last two rows $d_1=-d_2=r\,\delta w/2$ or $rw/2$ contributes
one power. On the full sphere the error is a separated-test error.
Only on spatial rays do we use the bound between powers of $1+H$.
The coefficient spaces include test derivatives and the original
identity. Include the finite spaces through $15/2$ reached by one
center derivative of $V$ or a charge on $Z'$. Fix a finite family of
common separated detectors for these spaces, including the empty
word for the scalar. Their matrix has a bounded inverse on its image
by separation in the original quotient. A derivative can be moved
to a smooth center test, and a charge to the finite list of varied
exteriors, keeping a fixed disjoint margin. This proves in the
finite coefficient norm
$$
 \|qU_\mu^{\rm loc}-\partial_\mu\Phi_r^{\rm loc}\|\le c r^{9/10}.
 \tag{1}
$$
Here and below a local derivative denotes its class in the enlarged
finite space. It is important to use the enlarged space also on the
right of a tested identity.

For angular motion write $V,Z'_\mu$ as one-forms on the sphere.
Pair the displacement equation against each smooth tangent test
$\beta$. In the term from $U_\mu$ move the angular derivative to
$-\operatorname{div}\beta$ **before** expanding. This bounds the pairing
of $d_{S^3}U_\mu^{\rm loc}-\partial_\mu V^{\rm loc}-qZ_\mu^{\prime\,\rm loc}$
by $c_\beta r^{9/10}$ on the same detectors. These coefficient functions
and one-forms lie in fixed finite rotation spaces. In fact a value at
one axis determines the equivariant tensor on its orbit by finite
matrix elements, and contraction with a tangent introduces at most
one further vector factor. Pick a basis of their dual by smooth
pairings. Inverting its fixed Gram matrix now gives the bound in
the entire finite space. No derivative of an uncontrolled remainder
has been estimated.

Use the normalized sphere measure and
$\mathcal L=\Delta_{S^3}^{-1}\operatorname{div}_{S^3}$ with zero mean,
$\Delta_{S^3}=\operatorname{div}_{S^3}d_{S^3}$. On a nonconstant
scalar harmonic of degree $l$ the inverse multiplier is
$-1/(l(l+2))$. Writing “av” for sphere average, we obtain
$$
 \left\|U_\mu^{\rm loc}(w)-(U_\mu^{\rm loc})^{\rm av}
 -\partial_\mu\mathcal L V^{\rm loc}(w)
 -q\mathcal L Z_\mu^{\prime\,\rm loc}(w)\right\|\le c r^{9/10}.
 \tag{2}
$$

## 2. The scalar and the mean descendant

By corrected Ring the difference between
$(\Phi_r^{\rm loc})^{\rm av}$ and $\xi\,1+qY_r$ has norm at most
$c r^{9/10}$, using the same fixed detectors. Here $Y_r$ is a left
scalar of right weight $1/2$ through weight $11/2$. This estimate
does not bound $Y_r$ uniformly.

In a good sector write $v$ for the vacuum value of $\varphi$.
By [Sectors, Theorem 4](overlap_schedule_sectors_dec26.md) the
expectation of the separated pair at a spatial direction is $v^2$.
Equivalently, move either dotted charge off the descendant in each
translation derivative of a chiral insertion. The derivative is zero
away from the other point. Large spacelike separation gives the
product of the two values by sector clustering, without a rate.
At a spatial direction the graph estimate controls its vacuum
matrix element with error $c r^{9/10}$. The vacuum value of
$\Phi_r^{\rm loc}(w)$ is independent of $w$. Indeed its finite
coefficient is Euclidean equivariant, and the vacuum functional on
that finite field space annihilates the Lorentz Lie algebra, hence
also its complex span and the compact Euclidean generators. This uses
neither a Euclidean action on $H$ nor nonspatial graph estimates.
Since the vacuum kills $qY_r$ for each fixed $r$,
$$
       |v^2-\xi|\le c_\lambda r^{9/10},\qquad v^2=\xi>0 .
 \tag{3}
$$
One countable sequence $r\downarrow0$ suffices for this implication.
In particular the division later uses the chiral moment, **not**
the Hermitian moment $\omega(\varphi^*\varphi)$.

Average (1) and subtract the center derivative of the last Ring estimate.
The $\alpha+$ component
$(U_{\alpha+}^{\rm loc})^{\rm av}-\partial_{\alpha+}Y_r$
has $q$-image bounded by $c r^{9/10}$. It has left spin $1/2$,
right weight one, charge $-1$ and total weight at most $13/2$.
Project in this fixed space onto $\ker q$. The error is bounded
by the norm of $q$ on the vector times the inverse of the least
nonzero singular value on the complement, or zero when the complement
is empty. Ring 1(a) gives a preimage of this projection in weight
at most six. Take its left spin $1/2$, right weight $3/2$
component, since $q$ preserves left spin and lowers right weight by
$1/2$. Thus the mean is a gradient plus $q$ of that primitive,
up to $c r^{9/10}$. The projection and lifting use the fixed common
field spaces. They do not require a uniform inverse across different
lattice resolutions or a faithful detector in every sector.

## 3. The radial endpoint as a closed-image problem

Now let $w$ be spatial. Use polarizations $z$ for the dotted plus
axis and $u$ its real-null partner, so $n=uz$, $n^0=1$ and
$n\cdot w=0$. For the mean split $Y_r$ into its dotted spin $1/2$
and higher-spin parts. The first is linear in $z$, by taking one
reference spin frame and rotating its highest-weight component.
The higher parts are left scalars of dotted spin at least $3/2$.
The angular $V$ is also linear in $z$ because $q'R$ is. In
particular its coefficients at given $w$ do not depend on $u$.

For the boost fixing $w$ along $n$, the two plus slots have
weights $1/2$ and the two minus slots $-1/2$.
The primitive for the mean has weight $1/2+3/2=2$.
The angular primitive $\mathcal L Z_n^{\prime\,\rm loc}(w)$ has
weight two as well. To check this use the entire tensor before
contracting the tangent. The charge $q$ has weight $-1/2$.
For a displacement component of weight $j$, $a_d$ has weight
$j+1/2$ and $a_n$ has weight $3/2$. In $b_{dn}$ the mixed formula
gives $j+2$ by its two terms, while the transverse plus-plus
slot gives the weight-two $B_*$. The displacement covector
accounts for the opposite $-j$. The round $\mathcal L$ commutes
with the compact stabilizer of $w$ acting on the finite harmonic
table and all the field slots. Its differentiated intertwining
relation holds for the complexified Lie algebra, which includes
this boost. Only the finite coefficient is continued. On the
radial ray itself $j=0$ and the full separated $Z'_n$ has weight
two also. All these statements are with the spin frame transformed
along with the field.

Use $V,Z'$ for the radial displacement from now on. For $0<b<r_0<1$
integrate the exact displacement equation with $dr/r$ from $b$ to 1.
Subtract the local coefficients inside the integral only on
$[b,r_0]$. In particular keep the entire interval $[r_0,1]$.
For $V$ the resulting convergent expression at the lower endpoint is
$$
 \int_0^{r_0}(V-V^{\rm loc})\,\frac{dr}{r}
             +\int_{r_0}^1 V\,\frac{dr}{r} ,
 \tag{4}
$$
and likewise for $Z'_n$. The omitted norm is at most
$(10c/19)b^{19/10}$ between fixed powers, since
$\int_0^b r^{19/10}dr/r=(10/19)b^{19/10}$. Center derivatives
and $q$ preserve the bound after increasing both powers by one,
by the cone and square-root charge bounds. In particular an
integrable change to a local coefficient must enter (4) with its
negative integral. Discarding the bounded initial interval or
retaining only the germ of the coefficient need not give (4).

Subtract from $U_n(1)$ the gradient of (4) and $q$ of the corresponding
$Z'_n$ expression. The resulting **fixed** form is within
$c b^{9/10}$ of a sum of the following local terms.

* A gradient of a spinor linear in $z$ at fixed $w$, coming from the
  spin-$1/2$ part of $Y_b$, angular $V$ at $b$ and
  $\int_b^{r_0}V^{\rm loc}\,dr/r$.
* $q$ applied to weight-two even fields from the mean, angular
  primitive and $\int_b^{r_0}Z_n^{\prime\,\rm loc}\,dr/r$.
* A gradient of the higher dotted spins of $Y_b$.

Indeed the displacement integral contributes these local integrals
with **positive** signs. The lower endpoint is replaced by (2) and
the approximation to the mean, with errors controlled first in
the coefficient space and then by the point-field graph bound.
The radial tail is smaller as just calculated.

Take this statement jointly at all finitely many samples used in
the next section. Use one spinor per circle for its gradient, and
take all entries of $Y_b$ from one rotated reference vector.
The space of the allowed local tuples before the gradient and
charge maps is finite-dimensional. The stated restrictions on it
are linear, including the common spinor, the fixed boost weights
and parity. Send it by these derivative and charge maps to the
finite product of spaces of forms between the chosen energy powers.
Its image is finite-dimensional and closed. The fixed tuple is
therefore in the image. Pick one preimage and add back (4) and
its even companion. This proves **exactly**
$$
                U_n(1)=\partial_n K_w(z)+qZ_{w,n}+\partial_n Y_>.
 \tag{5}
$$
No separate limit of the three local terms was taken. The same
argument works on the original Hilbert space before decomposition,
using the global graph estimate. Equality of the damped forms then
passes to the sectors with the same preimage. This also shows why
fitting a separate gradient for each sample would lose information.

For common compact center-time smearing the differences of these
forms converge on the smooth domain with each fixed output graph
norm and sufficiently many input powers. For unit energy intervals
$j,k$ multiply the double-compression bound by the cost
$c_N(1+|j-k|)^{-N}$ of the time-smearing kernel on the transfer
interval. Increase the input power by twice the graph exponent
and the output power, and sum with $N$ larger than the remaining
polynomial growth plus two. The same applies to adjoints and fixed
variations. The positive lower-endpoint approximants commute with
spacelike remote fields with the graded signs by the separated-product
argument in Descent §3. The subtractions are at the center. Passing to
the limit with these graph bounds proves the required locality on
a fixed enlarged segment, without a local spectral projection.

## 4. Long rays and finite recovery

The small-band bounds used to rescale the rays are proved in
[the soft estimate §1](corrected_ward_soft_curl_jan01.md) independently
of (5). They give Descent (8), including bounds for the adjoints.
For $r\ge1$ use $\sigma=\varphi-v$, keeping $\varphi$ unshifted
everywhere in §§1–3. Replace both single factors of $\varphi$
in $V,Z'_n$ by $\sigma$ to form $N_r,M_r$, leaving the two odd
products unchanged. Put
$W_r=a_{1,n}\sigma_2+\sigma_1a_{2,n}$. Since $q\sigma=0$ and
$d\sigma=d\varphi$ in the spatial variables,
$dW_r/d\log r=\partial_n N_r+qM_r$. Subtract $W_1$ from (5)
and integrate this last identity. For transfer $k$ the two displaced
singletons give opposite phases, hence for $R\ge1$
$$
 2v\cos(k\cdot w/2)a_n
  =\partial_n\left(K_w+\int_1^R N_r\,\frac{dr}{r}\right)
    +q\left(Z_{w,n}+\int_1^R M_r\,\frac{dr}{r}\right)
    +\partial_nY_>-W_R .                                          \tag{6}
$$
The sign of $W_R$ follows from $-W_1=-W_R+\int_1^R dW_r$.
The extra factor $r$ in both radial displacements is essential.
In the units $rH,\sqrt r\,Q$ the powers of $r$ on $M_r$ are
$4+1-3-2=0$ and $4+1-5/2-5/2=0$, and on $W_r$ the power is
$9/2-5/2-2=0$. For energies $L$ in the scaled units use the
small-band estimates up to $L=r$ and absorb the prefactors into
powers of $L$ above it. For the products at unit separation use
Descent §3 with these uniform single-field bounds. On a shell
of largest internal time transfer $K\gg1+L$ at least one factor
lowers energy by a fixed fraction of $K$. Partition into finitely
many boxes in the divided variables and commute that factor to
the right. Cutting the Schwartz time kernels at less than one
quarter of the spatial separation has tails smaller than every
inverse power of $K$ in each fixed seminorm. The uncut lowering
factor kills the input band, and every other factor costs only
fixed powers. This gives the uniform polynomial bounds required
for $r^4 M_r,r^{9/2}W_r$, also after fixed scaled variations.

For completeness the finite sampling can be fixed **before** (5).
On a unit transfer direction regard $k$ as the two by two spin matrix
and $A(z)$ as the column of two quadratics representing $a$.
Choose four real spatial unit axes $w$ for which the binary quadratics
$\det(kz,wz)$ are nonzero and pairwise nonproportional. In the complex
traceless spatial hyperplane the map $w\mapsto\det(kz,wz)$ has rank
at least two. If $k$ is invertible, its kernel in all matrices is
the line of $k$. At rank one the full kernel consists of the matrices
with image in the image of $k$, and trace is a nonzero functional
on that two-plane. The real spatial form complexifies to this
hyperplane, giving the required choices.

In fact one can fix **nine** spatial axes, independently of $k$.
For $b=1,\ldots,9$ take the unit direction of
$(2b,2b^2,1-b^2-b^4)$. Before normalization, the determinant for
$b<c<d$ is
$$
 4(c-b)(d-b)(d-c)\big(1-bcd(b+c+d)\big)\ne0 .
$$
Indeed the term in the third column $-b^2$ duplicates column two,
the constant gives the Vandermonde determinant, and the quartic
term factors out $bcd$ and leaves the degrees $0,1,3$, giving
the extra factor $b+c+d$. Thus the kernel contains at most one
axis and each inverse image of a complex line contains at most
two. At least four distinct nonzero projective classes remain.
In the Pauli frame a matrix with columns $(1,b+ib^2)^t$ and
$(-b+ib^2,1)^t$, divided by $\sqrt{1+b^2+b^4}$, carries the third
axis to the indicated unit axis. Apply it to the spinors
$(1,\zeta)^t$ for $\zeta=1,-1,i,-i,(3+4i)/5,(3-4i)/5$, normalizing
the null vectors as above. On an eligible circle at most two of
these six samples are zeros of the nonzero binary quadratic.
The [exact check](check_corrected_ward_descent.py) verifies the
determinants and the recovery matrices on timelike, spacelike
and null examples.

On each of the four chosen circles $u^t w z=0$ choose four distinct projective samples
with $u^t k z\ne0$. Such points exist since the real circle has
infinitely many projective points, and $u$ is the skew rotation of
$wz$ up to a nonzero scalar. Zero reading modulo a separate linear
$Y_w$ at these four points implies that the cubic
$\det(wz,A(z)-kzY_w(z))$ vanishes identically. The entries of $wz$
are relatively prime, so $A=kzY_w+wz L'_w$ with $L'_w$ linear.
Thus $\det(kz,A)$ is divisible by all four quadratics. A nonzero
binary cubic has at most three distinct degree-two divisors up to
scale, counting possible multiplicities in its factorization.
Consequently the cubic vanishes and all $L'_w=0$. The kernel on
$6+4\cdot2=14$ coordinates has dimension two, including at null $k$.
A nonzero order-12 minor stays nonzero on an open patch. Shrink patches
and take a finite smooth partition of unity on the compact transfer
sphere. This fixes the finite list. The cosine inverse in (6) is
smooth on each small divided shell, independent of the four samples
on a circle. Recovery of $C$ annihilates the kernel and costs one
power of the transfer radius, by the same minors after absorbing
that radius in each unknown gradient. There is no inverse invariant
mass in this operation.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
