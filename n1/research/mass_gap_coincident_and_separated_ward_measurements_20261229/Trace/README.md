# What a kinetic trace insertion and five completed measurements determine

At a finite cutoff, a constant kinetic insertion gives exactly $4h_{\rm old}^{-2}$ times a pair of **bare masses of the same chirality**, at any overlap. The coefficient refers to Trace (7) in centered operator order. A general charged pair has an additional contraction. For a fixed common null representative, five completed matrix measurements and specified two-point data determine its contacts with two charged masses in the scalar channel. Recovering those matrices requires mixed observations of the chosen representative.

Source keys refer to [the pinned passages](SOURCES.tsv). Work on the massless $SU(2)$ adjoint Majorana trajectory with trivial center background, all sectors summed and antiperiodic spin on all four axes. At a matched endpoint use Common (1), with the same microscopic geometry, coupling, links, spin lifts and ordered integral. Use the charge rule beyond its onset. For normalized observations require a nonzero integrated vacuum. Trace (10)–(11) uses its fixed box, real base displacement, selected subsequence with positive limiting compensated denominator and sufficiently large depths. The common limiting functional uses the selected cutoffs **first** and the periods **second**.

## 1. Literal coefficient and its normalization

Use undivided matrix elements between $\Omega_+$ and $\Psi$ at fixed links. Denote the two- and four-letter elements by $P_{ab}$ and $F_{abcd}$. Put $K_0=(1-D)C^{-1}$ for the charge matrix $C$. Skewness of $C,CD$ gives $D^{\mathsf T}C=CD$, hence $CK_0=1-D^{\mathsf T}$ and $K_0^{\mathsf T}=-K_0$. No inverse of $D$ occurs. Words (1), Erratum and Delete (1) give
$$
 \langle (DX)_i W\rangle_U=\sum_j (K_0)_{ij}\langle\partial_j W\rangle_U .
$$
The derivative deletes from the left. The terminal adjoint kills the bra because $X_j\Omega_+=0$.

Write $u=h_{\rm old}^{-2}$. The site bracket in Trace (7) is
$$
 \tau_o=-\sum_{s\text{ at }o,i} C_{si}(K_0)_{is}.
$$
Indeed moving $DX$ ahead of $X_s$ contributes the minus sign, including when the spectator is empty. Its subtraction gives zero undivided empty-spectator insertion. On a neutral spectator the charge projection in (7) can be omitted inside this matrix element. For comparison with FE (2), take the multiplier $X_s$, no derivatives or curvatures, and contract color as there. Its row is $2u_{\rm FE}((DX)_i X_s-(K_0)_{is})$ in slot notation, where $u_{\rm FE}$ is that row's slot factor. Thus the unprojected kinetic row is the contraction of these rows with
$-u\,g(a_No) C_{si}/(2u_{\rm FE})$, summed at the site and over sites. This conversion precedes projection. It does not identify the kinetic row with the fitted combination $a_r^4\sum_i\alpha_i\mathcal R_i$ of FE (13).

For each mass the two slots have one chirality. Delete successively on the words of lengths five and three. In the first pass the self contraction cancels $\tau_o$, and the four remaining hits have signs $+,-,+,-$ with the replacement at the front. Contracting $CK_0$ replaces each slot in place by $X-DX$. In the second pass each unordered pair occurs twice by skewness. The internal terms are $-2(K_0)_{ab}P_{cd}-2(K_0)_{cd}P_{ab}=0$ by Charge. Thus
$$
 \langle Y(1)X_aX_bX_cX_d\rangle_U=u(4F_{abcd}+2Z_{abcd}),\qquad
 Z_{abcd}=(K_0)_{ac}P_{bd}-(K_0)_{ad}P_{bc}
          -(K_0)_{bc}P_{ad}+(K_0)_{bd}P_{ac}.
$$
This also holds for repeated slots. For equal bare chiralities every surviving two-letter element is zero. In fact Words (5) allows the original four-letter element in that case only at index $+4$ or $-4$, respectively. The empty element vanishes there. Dividing at fixed links would lose precisely those contributions.

For opposite chiralities $K_0=-DC^{-1}$ on the cross entries. To see the sign and the need for the extra term, take the mixed four-slot block of Words, lines 123–139, with $c=s=1/\sqrt2$. For the order $1234$, $F=-1/2$, $P_{14}=(K_0)_{14}=1/2$, $P_{23}=(K_0)_{23}=-1/2$, and $Z=1/2$. The six-letter word on this block vanishes and $\tau=-2$, so $-\tau F=-1=4F+2Z$. This is a block check of the identity. It gives no estimate of an interacting average.

At sites $y,z$ of the two masses, put $g_a=g_b=g(y)$, $g_c=g_d=g(z)$. Mark both the row and its self subtraction. A single hit on $a$, with $f_s=F_{sbcd}$, gives
$$
 ((1-D)(gf))_a=g_a((1-D)f)_a-\sum_s D_{as}(g_s-g_a)f_s.
$$
Let $\mathcal E_4$ sum $\sum_s D_{as}(g_s-g_a)F_{sbcd}$ over the four choices of first slot with signs $+,-,+,-$, keeping survivor order. The profiled answer is
$$
 u\{(g(y)+g(z))(2F_{abcd}+Z_{abcd})-\mathcal E_4\}.
$$
For a joint test $p(x,y,z)$ use $g_s=p(x_s,y,z)$ separately for each fixed pair of mass sites. Vanishing at both hits leaves $-u\mathcal E_4$. No estimate at coincidence follows from the exponential decay used at positive separation in Trace Lemma 3.

## 2. From raw stencils to linear pair matrices

Use the two matrices $CP_\pm$ of Mass (1). In operator order the half in $\tfrac12 X^{\mathsf T}CP_\pm X$ disappears on increasing pairs. For physical centered Berezin letters remove all internal and mutual fine contacts at the same links and convert $\psi_a\psi_b$ to $-X_aX_b$ once, by Insert, Bilinear and Reflection (13). A coefficient already expressed on $X$ carries its own sign. The two mass conversions multiply to $+1$. Keep $Y$ in its operator convention throughout.

In the field-order basis of Match (1), the map from reading coordinates per physical volume to unweighted stencil coefficients, apart from $a^4 f(ay)$, is
$$
 C_j=(h^{[j]}_{N_j})^{-2}(M^{[j]}_{N_j-1})^{-1}\cdots (M^{[j]}_0)^{-1},
 \qquad U=C_2^{-1}C_1 .
$$
Include any fixed input coordinate conversion on the right and the same stencil conversion on the left. Restrict to charge two modulo four. Products (1) already converts an unscaled gluino pair by $a_r^{-3}h_r^2$ when needed. The original kinetic normalization $u$ stays outside these mass columns. Both chiralities have the same discrete charge, so an invertible charged column may mix them. For bare pair matrices $G^b,Z^b$ a change by a common coefficient map $C_*$ gives $G=C_*^{\mathsf T}G^bC_*$, $Z=C_*^{\mathsf T}Z^bC_*$ with the same smearing conventions. Zero diagonal of $Z^b$ need not survive. Sum the undivided insertions with their actual weights, integrate and divide once by the original vacuum. Then
$$
 \operatorname{cov}(Y(1),BB)=4uG+2uZ.
$$
Both mass means and their prescribed singleton subtractions vanish. There is no factorization of $K_0P$ under link integration.

**Reflection calibration.** Fix the real test of Match §§2–3 at one sufficiently large common level. Place the origin of the reflected profiles on a common time link plane, for example $a_0^1/2$ in unshifted coordinates. By Grid, Common (4) and Reflection §5, $a_0^1/a_s^j$ is odd on both hierarchies, so this is a link plane on every grid. Take periods large enough for the two disjoint lifts. Keep the spin signs of the lifted sites. Reflection of an ordered even pair acts antilinearly by $-\bigwedge^2(C\gamma_4)$ with conjugation in the spin coordinates of Signs §1. The minus reverses the pair. This differs from the linear parity $i\gamma_5\gamma_4$ of Trace (5). Neither an arbitrary reflection plane at finite mesh nor commutation of the common mass map with linear exchange is needed.

Write the reflected basis as $R e_i=\sum_k e_k J_{ki}$, so that $Rv=J\bar v$. Since $C$ preserves chirality and $\gamma_4$ exchanges it, the two equal-chirality pair lines are exchanged in bare spin coordinates. The invertible column conversion preserves their span. Thus $J$ is invertible on the charged subspace. With $H$ the ordered bilinear matrix on reflected and positive **profiles** in the original linear basis, the reflected Gram is $H_R=J^{\mathsf T}H$. Thus the reflected form is $v^\dagger H_R w$. Match (5) uses $U^\dagger H_{R,2}U$, while linear pairs use $U^{\mathsf T}H_2U$. The positive Hermitian part bound of Match §3 restricts to this doublet for large selected periods and then large depths depending on the period. It excludes a kernel in $H_R$, hence in $H$. This also holds in the iterated limit. Positivity need not hold for $H$ itself.

## 3. Finite subtractions and response

Take a literal neutral scalar trace label $\theta_2$ of total weight at most four in the common product. Use the entire translated scalar subtraction in the exponent (Translations (5)). Products (2), (4), (8) and Equivariance §4 give weights $3,2,1$ for trace with one, two, three masses. A single hit can produce only a charged mass doublet without derivatives. Two hits give a scalar of derivative order at most two. Three hits have charge two and allow no field or scalar. The mass pair separately allows a scalar through order two. These conclusions use equivariance of the full triangular construction. Individual raw band readings need not be equivariant.

Let $L$ be the added one-hit matrix, output in rows, and $S,K$ the pair and triple scalars with subtraction sign. Write $m=\omega(\theta_2(g))$, $R=\omega(\theta_2(g)B(f)B(b))$ for the ordinary reading, $G=G(f,b)$, $G_1=G(gf,b)$, $G_2=G(f,gb)$. Expanding the even exponential on three distinct source copies gives
$$
 T=R-mS+L^{\mathsf T}G_1+G_2L-K,\qquad
 T_c=T-m(G-S)=R-mG+L^{\mathsf T}G_1+G_2L-K .
$$
For the disjoint calibration put $g=0$ near the first support and $g=1$ near the second. Then $T-R=HL$. In comparing the original minimal and common prescriptions, first match the mass inputs **and outputs**. In original coordinates the common one-hit map becomes $U^{-1}L_2U$. Writing $T_2,R_2$ for the pulled-back matrices $U^{\mathsf T}T_2^{\rm orig}U,U^{\mathsf T}R_2^{\rm orig}U$, we obtain $L_1-U^{-1}L_2U=H^{-1}[(T_1-T_2)-(R_1-R_2)]$. This formula retains both ordinary triples. Minimal Lemma 1 and Trace Lemma 5 give the old contact restrictions. The old minimal recursion may mix higher components downwards. With three charged spectators each added one-hit field multiplies the remaining pair $BB-S$, producing the three negative products of disjoint counterterms. Each subtracted two-hit number multiplies the remaining singleton. A vanishing vacuum value in this charged channel permits no omission inside a larger word.

The common signed sum $-\sum_{s=r}^{N-1}B_s^{-1}z_s$ follows by telescoping Products (4) with $B_s$ the full homogeneous mass column in the same units as $z_s$, including volume, and $r=\min\{s:J_s\ge5\}$. Indeed $B_{s+1}=F_s B_s,\ V_{s+1}=F_s(V_s-z_s)$ with $F_s=L_{s+1}^{-4}\mathcal M_s^{-1}$ on the charged weight-three block (Columns (6)–(7)). Hence $B_{s+1}^{-1}V_{s+1}=B_s^{-1}V_s-B_s^{-1}z_s$, with $V_r=0$ and $L=B_N^{-1}V_N$.

For the action response use $g=1$. At real base displacement $t_0=\delta^0$, hold the two reference inputs fixed along a path with the original bare action family, the same cutoff, spacing, period and unweighted stencil basis. Assume that the required refitted columns and subtractions exist along it. Put $P(t)=C(t_0)^{-1}C(t)$ for their bare coefficient map, $W(t)$ the ordinary pair with both **bare** stencils frozen at $t_0$, and $\mathcal G=P^{\mathsf T}WP-S$. Here $S(t)$ is the translated subtraction for the actual reference inputs at $t$. For endpoint compensation require $H(t)$ invertible for the frozen pair at that endpoint. A mixed reading $H(t)P(t)$ then determines $P(t)$, and $P(t)^{-\mathsf T}(\mathcal G(t)+S(t))P(t)^{-1}=W(t)$. For derivatives assume the required entrywise real differentiability. With $D_*=C(t_0)^{-1}\dot C(t_0)$, $J_S=\dot S(t_0)$ and $G=W(t_0)$, the two moving inputs and subtraction contribute $D_*^{\mathsf T}G+GD_*-J_S$.

Let $x,y$ be the multipliers of Trace (11), $\theta_1$ its old trace singleton, $E=\operatorname{cov}(\theta_1-\theta_2,BB)$, and $Q=\operatorname{cov}(\mathsf Q_N,BB)$. All use the same ordinary integral. The frozen derivative from Trace (10)–(11) is $x(R-mG+E)+y(4uG+2uZ)+Q$. Substitution gives, at the base point,
$$
 \dot{\mathcal G}=xT_c+xE+Q+2yuZ
 + A^{\mathsf T}\mathcal G+\mathcal G A
 +\underbrace{xK-J_S+A^{\mathsf T}S+SA}_{\text{diagonal correction}},
 \qquad A=D_*-xL+2yuI .
$$
Dropping just the correction is equivalent to $J_S=xK+A^{\mathsf T}S+SA$. Tests with disjoint mass supports miss all of it. The fixed-fit construction of Products gives no coupling derivative. When the old label is the one used in Older (9) and $\theta_2=c_N(\theta_1)$ after reference conversion, $E=\operatorname{cov}(R^{n_N(\theta_1)}+\overline E_{\theta_1},BB)$. Bound (8) allows growth of $n_N$. Its use here supplies no bounded null family for FE Theorem 2. If a different representative or projection is used, include its difference in $E$. The covariance bounds for separated words do not remove $E,Q$ or $Z$ at overlap.

## 4. Five measurements of a specified completed null insertion

Algebra (16)–(18) gives a relation of separated classes,
$$
 [\theta]+(\bar r[F]+r[\bar F])/(2a_{\rm alg})=0 .
$$
It does not prescribe a joint microscopic lift. There is a useful degeneracy check. If an old vector realizing the left side belongs to $\mathcal N_1$ of Older Theorem 2, applying the same linear comparison map $r_{\rm cmp}$ to all its terms gives the **zero vector**, since $\ker r_{\rm cmp}=\mathcal N_1$. All completed readings of that combination are then zero by linearity. A potentially nonzero null contact requires a specified lift retaining the difference from this choice. A fixed-box relation alone does not establish membership for a different selected limit.

Fix a common representative $V\in\mathcal N_4$ of charge zero, scalar under proper signed permutations, with the actual products of Null §§1–3. One may work throughout with the corresponding projected insertion. Use the joint test $p(x,y,z)$ for $V,B_i,B_j$. Define
$$
 \mathcal R(p)=\omega(T(VBB)(p))-\nu(V)\int dx\,\omega(T(BB)(p(x,\cdot,\cdot))).
$$
Define $A(p),B(p)$ as the completed ordered pair matrices on $p(x,x,z)$, $p(x,y,x)$ respectively, with the surviving mass order unchanged. In the second case the pair arguments are $y,x$. With $v=y-x,\ w=z-x$, let $I_0,I_1,I_2,I_{12}$ integrate the jets $1,\Delta_v,\Delta_w,\partial_v\cdot\partial_w$ at $v=w=0$ over $x$, holding $x$ fixed during differentiation.

Apply Null (5)–(6) after projecting the identity equivariantly, including the spectator when transforming a test. This is valid by charge covariance and the proper signed permutations of the common functional. The one-hit weight is three, leaving only an undifferentiated charged mass and no number. The two-hit weight is two, leaving only numbers. Inversion in four axes removes odd jets. A flip of one index and a spare axis removes each off-axis quadratic, and proper signed permutations equate diagonal components. Only the four indicated relative jets remain. Hence
$$
 \mathcal R(p)=L_c^{\mathsf T}A(p)+B(p)L_c+
 I_0(p)C_0+I_1(p)C_1+I_2(p)C_2+I_{12}(p)C_{12}.
$$
Here the numbers enter **additively**. The partial readings include the completed lower contacts, even at overlap. The same one-hit map serves both ordered copies by the subset rule and even permutation symmetry.

Use the preceding plateau with the limiting $H$. For the other tests take $p_q=\rho(x)\eta(y)\eta(z)q(v,w)$, with $\rho,\eta$ smooth compact, $\int\rho=1$, and $\eta=1$ near the support of $\rho$. The four integrated jets give the coordinate vectors in the displayed order. The following table gives the reconstruction in the linear basis. Each $A,B$ in it is evaluated on that row's test.

| Test | Recovered matrix |
|---|---|
| Plateau | $L_c=H^{-1}\mathcal R(p_{\rm pl})$ |
| $q=1$ | $C_0=\mathcal R(p_q)-L_c^{\mathsf T}A-BL_c$ |
| $q=v_1^2/2$ | $C_1=\mathcal R(p_q)-BL_c$ |
| $q=w_1^2/2$ | $C_2=\mathcal R(p_q)-L_c^{\mathsf T}A$ |
| $q=v_1w_1$ | $C_{12}=\mathcal R(p_q)$ |

The last test vanishes identically on **both** partial diagonals. Its mixed jet is one, with no factor of two. The five triple matrices suffice given $H,A(p_1),B(p_1),B(p_{v_1^2/2}),A(p_{w_1^2/2})$ and the mean subtraction. The table proves uniqueness in this channel. For two copies of the same doublet, exchanging the two even labels and profiles also gives $C_2=C_1^{\mathsf T}$, $C_0=C_0^{\mathsf T}$, $C_{12}=C_{12}^{\mathsf T}$, useful consistency checks. No minimality of the five tests is assumed. Null (5) extends the recovered coefficients to allowed separated spectators. The two-hit number then acts on the completed remaining word. A third charged hit has weight one and charge two, eliminating its full local term.

## 5. Which finite combination has this limit

For a bounded family $V_{d,N}\in\mathcal N_{d,N}$ converging to the chosen $V$ in the prescribed iterated limits, take the centered completed triple at the cutoff. Use the same charge and scalar channel, projecting the full reading if necessary. Center with the **finite** mean acting on the corrected pair in each tensor summand. The four polynomial tests are finite sums of products of smooth compact profiles. FE Theorem 2 gives convergence of the combined left side and its mean term on these fixed tests. Its variation formula has an $O(a_N^{1/20})$ remainder for fixed period and fixed test beyond the stated onset. The exponent expansion of §3 itself is exact. No such rate for convergence to the four-space coefficients follows.

In the projected scalar subtraction at each site, include site weights and write the seven coefficients as $k_0,k_x,k_y,k_z,k_{xy},k_{xz},k_{yz}$ for evaluation, the three absolute Laplacians and the three mixed dot products. The same finite group argument gives these seven before restricting the trace profile. Testing one site by the germs $1,t,t^2/2$ cut off strictly within half a mesh recovers them without integration by parts. With $g=1$ only $k_0,k_y,k_z,k_{yz}$ remain. If the pair subtraction is differentiable on all these tests at fixed mesh, its four coefficients are differentiable by the same extraction. The omission test of §3 then equates those four coefficients of $J_S-A^{\mathsf T}S-SA$ and $xK$ at each site and ordered entry. A derivative on one chosen test would establish only its own equality. Those shrinking tests have no uniform smoothness claim. For the fixed physical probes of §4, the actual contributions to $K$ at a site are as follows, with $\rho,\Delta\rho$ evaluated there.

| $q$ | Contribution to the subtracted scalar $K$ |
|---|---|
| $1$ | $\rho k_0+(\Delta\rho) k_x$ |
| $v_1^2/2$ | $\rho(k_x+k_y-k_{xy})$ |
| $w_1^2/2$ | $\rho(k_x+k_z-k_{xz})$ |
| $v_1w_1$ | $\rho(2k_x-k_{xy}-k_{xz}+k_{yz})$ |

Indeed the two relative linear factors have absolute gradients $(-1,1,0)$ and $(-1,0,1)$ in axis one. For the quadratics all lower jets vanish on the diagonal, so derivatives falling on the bumps cannot contribute. In particular, denoting the ordinary finite triple minus the finite insertion mean times the **raw** pair on the joint test by $\operatorname{Cov}_{d,N}$, one gets
$$
 C_{12}=\lim_{d\to\infty}\lim_{N\to\infty}
 \left\{\operatorname{Cov}_{d,N}(V_{d,N},BB;p_{v_1w_1})
 -\sum_o\rho(a_No)\,[2k_x-k_{xy}-k_{xz}+k_{yz}]_o\right\}.
$$
To apply the projection without assuming that each finite null space is invariant, take the finite symmetry average of the original readings and their transformed tests. Use FE on the original convergent family with each of those fixed tests. The limit agrees with the projected identity by covariance. For a projected family the covariance and $k$ above are taken in that same projection. The one-hit terms vanish by restriction. For the literal kinetic contribution alone §1 leaves its commutator. Neither that contribution nor the scalar sum separately has a limit supplied here. In particular the mixed observation is centered even though both partial restrictions vanish.

The remaining physical inputs are a compatible microscopic lift of the normalized trace and both top components, its mixed readings with the same mass columns and corrected lower products, and control of the overlap remainders for any proposed simplification of the action response. The construction does not yield the U13 weighted local operator product and energy remainder on the selected graph.
