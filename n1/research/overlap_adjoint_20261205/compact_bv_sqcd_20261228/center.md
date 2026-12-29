# Center flux, discrete chiral rotations and a baryon background

The mixed phase of [the $SU(2)$ center theorem](../nonabelian_center_index.md) has a finite-overlap counterpart for **every simple group**, and for products and simultaneous central quotients. The calculation below gives the integer congruence on the original gauge support, with every cutoff source retained. A separate application explains how to allow defining quarks by including a background baryon field. The root data, matter trace factors and examples can be computed with [lie_data.py](lie_data.py) and are specified in [the representation guide](representations.md).

## 1. Background and normalization

First let $S$ be compact, simply connected and simple, $Z\subset Z(S)$ a subgroup of its center and $G=S/Z$. Take a closed plaquette cochain $b$ valued in $Z$ and integrate $S$ links with the lifted single-face weight on $b_p U_p$, as in [Products (1)–(3)](products.md#1-finite-identity). Require every dynamical representation to descend to $G$. A background is also allowed as one sector of the quotient prescription. We need three smallness conditions on the closed lifted support.

1. Corrected plaquettes lie in a chart about one of $S$ on which the represented principal logs are given by the differential of the same log in $S$.
2. The descended represented plaquettes have operator chord at most $1/60$, including a faithful block of $G$. Include a faithful block for interpolation even if the physical color is only the adjoint.
3. The canonical lift of the face holonomy in the connection constructed below is $b_p U_p$. This follows from a sufficiently small cap as detailed next.

All three and the separation condition (2) of Products can be imposed at once by tightening the faithful cap in the **lifted** group, using the prescription of [Common index section 1](common_index.md#1-statement-and-a-choice-of-collar). In fact take a simply covered identity ball $O$ in $G$ and a smaller one lifting to the chosen near-identity chart in $S$. A faithful unitary image near identity measures distance in the Lie algebra up to fixed constants. By the four-step curvature recurrence in Common index the maximum curvature tends to zero with the maximum original represented chord. The sweep of every face stays in $O$ if this bound is small enough. Thus its lifted endpoint starting at identity is the near-identity lift, which here is $b_p U_p$. Equivalently one may verify these conditions directly, as in the original binary calculation. No use of this lemma at a looser cap is implicit.

Orient the planes as $12,13,14,23,24,34$. Write $\beta_{ij}\in Z$ for the respective products of $b_p$. We use Hermitian Cartan coordinates $H$ with exponential $\exp(2\pi i H)$ and basic invariant form $(\ ,\ )$ in which long roots have squared length two. For a representation $R$ define its trace index $\ell_R$ by
$$
     \operatorname{tr}_R(H H')=\ell_R (H,H'),\qquad
                  \ell_{\rm ad}=2h^\vee .                                    \tag{1}
$$
Here and below a product of two Cartan variables in a representation means their represented Hermitian matrices. Thus $\ell_R=2T(R)$ in the usual $SU(N)$ conventions. For any symmetric form $B$ let
$$
           P_B(H)=B(H_{12},H_{34})-B(H_{13},H_{24})
                                          +B(H_{14},H_{23}).
$$
Take coweights $\lambda_{ij}$ with $\exp(2\pi i\lambda_{ij})=\beta_{ij}$. Put $P(\beta)=P_{(\ ,\ )}(\lambda)\bmod 1$. This is independent of lifts since a coroot pairs integrally with any coweight. Indeed for a simple root $\alpha$ the pairing with its coroot is $2\alpha(\lambda)/|\alpha|^2$, with $2/|\alpha|^2\in\{1,2,3\}$.

**Theorem.** For a fixed choice of $\lambda$ there is **one** integer $k(U)$ for which the literal Wilson overlap indices obey
$$
 \nu_R(U)=\ell_R\big(k(U)-P_{(\ ,\ )}(\lambda)\big)
           \quad\text{for every indicated block }R .                         \tag{2}
$$
In particular for a pure massless adjoint a rotation with positive-chirality angle $\alpha=\pi/h^\vee$ has on the original saturated source law the phase
$$
                       e^{i\alpha\nu_{\rm ad}}=e^{-2\pi i P(\beta)}.          \tag{3}
$$
The sign is for the orientation, positive exponent and generator of this packet. It reverses on reversing the chiral generator. A nontrivial value is a statement about the source law, even when the corresponding empty fermion integral is zero. At zero flux the generator always gives phase one. Adjoints with their algebraic pairs may use [Regulator (9)](regulator.md#a-finite-axial-identity-including-the-yukawa-interaction). For an undoubled pure gluino the infinitesimal generator $i\Gamma(1-D)$ also preserves the action and has the same trace. An assertion of periodicity of that particular matrix on arbitrary unphysical columns is unnecessary.

## 2. The bundle comparison behind the integer

Here is a proof of (2), including the normalization of the possible integer shift. We use the basic root data of a compact simply connected group (its cocharacter lattice is the coroot lattice), the maximal-torus fibration and integral characteristic classes of line bundles. We spell out the integrality argument to avoid assuming an instanton normalization for a quotient.

The common cubical connection of [Common index](common_index.md) has structure group $G$. The obstruction to lifting its bundle to $S$ on the two-skeleton is represented by the corrected face cochain up to the common sign convention for boundary orientation. More explicitly compare the product of chosen edge lifts with the lift given by sweeping the face in a disk frame. Their ratio, disk lift times inverse product, is $b_p$. This is the cellular obstruction since changing an edge lift changes the mismatch by a coboundary and a disk has a unique lift after a frame at its basepoint is fixed. For the toral reference choose a constant curvature with periods $2\pi i\lambda_{ij}$ in these Cartan coordinates. It exists by scalar line bundles for a basis of the cocharacter lattice of the quotient torus. The same disk-over-edge convention gives periods $\exp(2\pi i\lambda_{ij})$ since the lifted torus edge factors telescope on each plane. Thus the reference and original have the same two-skeleton obstruction. Their characteristic numbers in each block from (2) of Common index for the reference are exactly $-\ell_R P_{(\ ,\ )}(\lambda)$, by integrating the product of the two constant forms.

For clarity, principal $G$ bundles on a three-dimensional CW complex are classified by that obstruction in $H^2(-;Z)$. Trivialize on the one-skeleton since $G$ is connected. The boundary loops of the two-cells have classes in $\pi_1G=Z$ changed by coboundaries when the trivialization is changed. Matching the classes extends an identification over the two-skeleton, and there is no new obstruction on three-cells since $\pi_2 G=0$. One way to see this last fact is to apply the exact sequence for the simply connected cover $S$ over $S/T$ with maximal torus $T$. The flag has an even cell in dimension $2\ell(w)$ for each Weyl element $w$, by the Bruhat decomposition. In particular it is simply connected with $H_2$ free of rank $\dim T$ and $H_3=0$. The boundary map $\pi_2(S/T)\to\pi_1(T)$ is onto by $\pi_1 S=0$, and therefore an isomorphism by Hurewicz and the ranks. This gives $\pi_2 S=0$ and the same for its discrete quotient.

Choose the usual torus cell structure with one four-cell. Two such bundles identical on the three-skeleton differ on that cell by a clutching map from $S^3$ to $G$, which lifts to $S$. Equivalently remove a small ball inside the cell, extend the identification outside by retraction, and glue the two balls with opposite orientations. The difference of characteristic integrals is the integral on the resulting clutching bundle over $S^4$. Indeed one may choose connections agreeing outside the balls and in a collar, as varying a connection changes the four-form by an exact form $2\,d\,\operatorname{tr}(\dot A\wedge F)$ at first order. No equality of the original transport systems away from a ball is required.

To check that the **basic** integral on such a sphere is integral, let $f:S^3\to S$ be the lifted clutch and $p:S\to S/T$. Form $X=(S/T)\cup_{p f}D^4$. Extend the principal $T$ bundle $S\to S/T$ over the attached disk by the boundary section $f$ of its pullback. The induced $S$ bundle is canonically trivial on the flag via $[g,h]\mapsto gh$ in the extending factor, and in that trivialization the boundary transition is $f$ up to orientation. It is the pullback of the indicated clutching bundle under $X\to X/(S/T)=S^4$. The map on integral fourth homology is onto by the relative sequence and $H_3(S/T)=0$. On a $T$ bundle the basic four-class is the polynomial
$$
                    -\tfrac12\sum_{i,j}(\alpha_i^\vee,\alpha_j^\vee)\,
                                               c_i c_j                       \tag{4}
$$
in the integral line classes $c_i$ dual to the simple coroots. This follows by restriction of the invariant curvature form, or by splitting the torus representation into characters and using the line-bundle formula for the Chern character. It is integral because the coroot Gram matrix is integral with even diagonal. To use characteristic classes on the CW space $X$ one can define the real basic class as minus the degree-four Chern character of the adjoint divided by $\ell_{\rm ad}$, and use naturality. Its restriction is (4). Pair the pulled-back class with any integral lift of the sphere class. This proves the asserted integrality, and the invariant form identity (1) now gives the same integer multiplier for every color. This proves (2).

## 3. All simple types and a check on global form

For one cyclic center generator $z=\exp(2\pi i\lambda)$ the entry $B_{11}$ below is $(\lambda,\lambda)$. Multiply it by $b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23}$ using any integer lifts of the six powers of $z$. For two generators use the displayed symmetric Gram matrix instead, including both cross terms in each complementary pair. The last column is the smallest positive power of (3) trivial for **all** fluxes of the full center on the spin four-torus.

| Simply connected group | $h^\vee$ | center | $B$ on generator lifts | power |
|---|---:|---|---|---:|
| $SU(N)$ | $N$ | $\mathbb Z_N$ | $(N-1)/N$ | $N$ |
| $Spin(2n+1)$, $n\ge2$ | $2n-1$ | $\mathbb Z_2$ | $1$ | $1$ |
| $USp(2n)$ | $n+1$ | $\mathbb Z_2$ | $n/2$ | $2/\gcd(2,n)$ |
| $Spin(2n)$, $n\ge5$ odd | $2n-2$ | $\mathbb Z_4$ | $n/4$ | $4$ |
| $Spin(2n)$, $n\ge4$ even | $2n-2$ | $\mathbb Z_2^2$ | $\frac14\begin{pmatrix}n&n-2\\n-2&n\end{pmatrix}$ | $2$ |
| $E_6$ | $12$ | $\mathbb Z_3$ | $4/3$ | $3$ |
| $E_7$ | $18$ | $\mathbb Z_2$ | $3/2$ | $2$ |
| $E_8$ | $30$ | trivial | $0$ | $1$ |
| $F_4$ | $9$ | trivial | $0$ | $1$ |
| $G_2$ | $4$ | trivial | $0$ | $1$ |

For $A$ use the traceless lift with one entry $(N-1)/N$ and the rest $-1/N$. For $B,D$ use standard unit coordinates, the $B$ generator $e_1$ and the two $D$ spin lifts $(1,\ldots,1,\pm1)/2$ (one for odd rank). For $C$ use the all-half lift with Cartan metric $2I$. In the exceptional rows use the simply laced Cartan matrix on a chain of length $r-1$ with an extra vertex at the third, for $E_r$. The first endpoint fundamental coweight for $E_6$ and the long-arm endpoint for $E_7$ have the displayed norms from the diagonal inverse Cartan entries. The remaining determinants are one. The [root calculation](check_lie_data.py) verifies the Gram entries, orders, dual Coxeter numbers and the index of the adjoint independently by root enumeration. These coefficients agree with the continuum fractional parts of [Córdova–Freed–Lam–Seiberg, Tables 1 and 3](https://arxiv.org/pdf/1905.13361v3#page=4) on this spin torus, after accounting for the factor of two in the square of an integral two-class and the sign in (3). We have made no claim about general four-manifolds or their torsion classes.

For a subgroup $Z$ the test is the least integer $d_Z$ making the pairing on its generator lifts integral. It suffices to test one nonzero $12$ flux and one nonzero $34$ flux at a time, by bilinearity. For instance on $SU(N)/\mathbb Z_k$ it is $k/\gcd(k,N/k)$ using $(N/k)\lambda$ as lift. In $Spin(4n)$ even when both chosen generators have integral square, the off-diagonal pairing can be half-integral. For $SU(2)$ the congruence from (2) is $\nu_{\rm ad}=2\mathfrak p(b)\pmod4$, exactly the binary law, where $\mathfrak p$ is the signed complementary sum. At $N=3$ a unit $12$ and a unit $34$ power give $\nu_{\rm ad}=2\pmod6$ and phase $e^{2\pi i/3}$.

All the tests occur for the actual regulator at sufficiently fine cutoff. Sample the toral reference of section 2 on a fine lattice on a fixed smooth torus. The lift mismatch is in the desired cohomology class, so by changing the lifted links centrally one obtains the prescribed representative $b$. The corrected faces approach one uniformly. They lie in the positive cap at sufficiently small spacing. Equation (5) of Common index applied to this fixed reference gives convergence of the integer to its characteristic integral and hence eventual equality. The same argument works after inserting any fixed number of unit sphere clutches in small balls. Such a clutch is the image under a long-root $SU(2)$ subgroup of the quaternionic Hopf bundle over $S^4$. Its basic form has index one under this embedding since its coroot has squared length two. The Hopf line as a rank-two complex bundle has second Chern number $\pm1$ because its oriented sphere bundle is $S^7$ and the Gysin sequence makes the Euler class a generator. Either sign is available by orientation reversal. This verifies sharpness in the integer direction, for each fixed desired shift on sufficiently large boxes.

In particular at fixed sector weights the pure adjoint quotient theory has the subgroup generated by the $d_Z$-th power of the zero-background discrete rotation, as tested on the full source law. Sufficiency follows sector by sector. For necessity one may insert a test supported in a chosen sector of [Products (3)](products.md#1-finite-identity), then saturate all odd columns. These sectors have positive gauge volume by the preceding construction, even when their empty massless contribution vanishes. This is a statement on the summed physical source algebra with its ordinary chiral charges. It does not identify a pattern of spontaneous symmetry breaking.

## 4. Products and an arbitrary connected global form

For a compact connected group write its universal cover as $\mathbb R^t\times\prod_i S_i$ and its discrete central kernel as $\Lambda$. Use the same small lifted chart for every face, comparing the canonical lift with the product of chosen edge lifts. The six periods in $\Lambda$ are defined as above, now allowing infinite order. Equivalently the lifting obstruction of the common cubical bundle supplies them, using the two-skeleton argument. Choose commuting Cartan logarithms $\lambda_{ij}$ of these elements in the cover, using the additive coordinate divided by $2\pi$ in the vector group. Let $B_R$ be the full Hermitian trace pairing on this Cartan including the abelian block. Then
$$
                  \nu_R=\sum_i\ell_{R,i} k_i-P_{B_R}(\lambda).                 \tag{5}
$$
Here $\ell_{R,i}$ already includes dimensions of spectator factors. The obstruction matching works unchanged since the universal cover has $\pi_2=0$. A difference on the four-ball lifts into the product, with the vector part contractible, leaving one integral basic contribution per simple factor by (4). The torus reference is well defined since each chosen $\lambda_{ij}$ exponentiates to identity in the actual group. The trace form pairs the semisimple and central summands trivially, and two distinct simple ideals trivially, by invariance and perfectness. This proves (5), including a non-diagonal identification of finite centers and circles. Center characters of matter must vanish on the full kernel. The result for any admissible axial angle that removes the integer terms follows by exponentiating (5). The continuous Lie-algebra cancellation test removes the period term as well when the full trace form, including the abelian part, cancels.

## 5. Defining SQCD in a baryon background

A defining quark does not descend through a color-center quotient alone. There is a different physical experiment that retains the quarks. Fix background links for baryon number acting with opposite unit charges on $Q,\widetilde Q$. The combined group is
$$
           (SU(N)\times U(1)_B)/\{(z,z^{-1}):z^N=1\}
                                      \simeq U(N) .
$$
For a prescribed color correction $b_p$ choose scalar phases $v_e$ with $v_p=b_p\exp(i\theta_p)$ and small $\theta_p$, and color links with $b_p U_p$ in the sufficiently small original color chart. Then the defining pair sees the ordinary periodic links $v_e U_e$ with plaquette $e^{i\theta_p}(b_p U_p)$. Simultaneous relifting is $U_e\mapsto a_e U_e$, $v_e\mapsto a_e^{-1}v_e$, $b_p\mapsto b_p(da)_p^{-1}$. The adjoint sees the same curvature block as before. Only color is integrated. Use the same realification, baryonic moment signs, total Pfaffian and onsite Yukawa terms with the combined matter transports. They are well defined and relifting invariant. Choose the caps and angles small enough to meet the represented bounds of Common index, with $\operatorname{tr}\log(b_p U_p)=0$ in the defining color block and no eigenangle wrap on addition of $\theta_p$. One may first tighten the color collar and then use a fine enough baryon background.

The determinant class of the combined bundle has periods
$$
               m_{ij}=\frac N{2\pi}\sum_{p\text{ on }ij}\theta_p,\qquad
                 e^{2\pi i m_{ij}/N}=\beta_{ij}^{-1}.                       \tag{6}
$$
These are independent of the fluctuating color links. The second identity is the product of the $v_p$ on the plane. Every such choice of integral periods is attainable with uniformly small $\theta_p$ on sufficiently large boxes: spread $2\pi m_{ij}/N$ equally over that plane's faces and use the same values on parallel copies. The closed circle two-cochain $b_p e^{i\theta_p}$ has all periods one. It is therefore a coboundary by the cubical splitting in [Products](products.md), valid with arbitrary abelian coefficients. This supplies the $v_e$. Positive color backgrounds exist by section 3.

For $f$ defining pairs and $\mathcal W=0$ use $r=1-N/f$. [Winding (6)](winding.md#5-defining-sqcd-in-sun-and-un) gives at every supported field the R Jacobian integer combination
$$
        \nu_{\rm ad}-(N/f)\nu_W=2\mathfrak p(m),\qquad
        \mathcal I_{b,v}(O\circ e^{\alpha\delta_R})
                      =e^{2i\alpha\mathfrak p(m)}\mathcal I_{b,v}(O).           \tag{7}
$$
This phase is a background response, distinct from the large-rank collar effect in Winding. For instance $SU(3)$ with two pairs and $m_{12}=m_{34}=1$ has phase $e^{2i\alpha}$ at the R charge $-1/2$ of the squarks, while the zero-background continuous R law is anomaly-free. In this example the fixed-background empty functional vanishes by (7). One must use the undivided identity or saturated words there. The source test for the anomaly remains nonzero with $t>0$ by insertion of the odd top monomial. This calculation couples a real vector flavor background. It does not supply a gauge measure for unrelated unpaired chiral fermions or for independent chiral flavor gauge connections.
