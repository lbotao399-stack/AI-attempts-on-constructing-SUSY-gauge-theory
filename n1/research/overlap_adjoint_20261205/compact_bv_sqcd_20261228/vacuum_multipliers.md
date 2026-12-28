# Change of vacuum weights by flux, from inequalities at a cut

## 1. A criterion independent of the regulator

Consider the **untwisted** conditional construction of [Local relativistic fields](simple_wightman.md), [Completed products](simple_completion.md) and [Positive products](simple_positive.md), on a common four-space limit. We write $\mathcal H$ for its reflection Hilbert space, $\Omega$ for its vacuum, $\mathsf E$ for the zero-energy projection, and $\mathcal R_\mu$ for antilinear reversing reflection in coordinate $\mu$. Use disjoint products of completed insertions as in Completed products section 1. All the fields here use the *same* renormalization prescription whatever the flux. We require only **proper signed spin** covariance of that prescription at internal coincidences.

Let $\Gamma$ be a finite abelian group and $\beta\in\Gamma^6$ a two-form flux, i.e. a label on the six coordinate planes, with inverse for the opposite orientation. Write $\beta^{[\mu]}$ for the result of setting all entries carrying $\mu$ to the group identity. Suppose given continuous translation-invariant linear forms $w_\beta$ on those Euclidean products, with $w_0=\omega_\infty$, the reference functional. Here and below $0$ denotes the trivial flux. There is **no division** by $w_\beta(1)$. Assume for arbitrary linear combinations of products in one open half-space and every coordinate axis
$$
  |w_\beta((\mathcal R_\mu F)G)|^2
     \le w_{\beta^{[\mu]}}((\mathcal R_\mu F)F)\,
                  w_{\beta^{[\mu]}}((\mathcal R_\mu G)G),            \tag{1}
$$
where the two forms on the right are positive. Continuity refers to the fixed finite lists of test arguments with the stated separations, including arbitrary joint tests for each completed insertion.

**Result.** There are unique bounded operators $T_\beta$ such that, with $\mathcal H$ always identified by using axis 4 for Euclidean time,
$$
 \begin{split}
    w_\beta((\mathcal R_4 F)G)&=\langle[F],T_\beta[G]\rangle ,\\
       T_0&=1,\qquad |T_\beta|\le T_{\beta^{[\mu]}}\le1
                                      \quad\text{for each }\mu.    \tag{2}
 \end{split}
$$
The $T_\beta$ belong to an **abelian** algebra of operators commuting with translations, the Lorentz action, the supercharges and every smeared local field. This is the algebra of multipliers on the vacuum sectors. In particular termwise positivity in every flux is unnecessary. A zero of $w_\beta(1)$ need not make $T_\beta$ zero. The criterion applies to finite products of the reference theories with their common coordinate symmetries as well.

We give the proof, including the facts about the zero-energy space, since (1) in an alternative axis would not by itself give a bounded form in the prescribed time direction. We use [Sectors sections 2–3](../overlap_schedule_sectors_dec26.md) at the parent revision of Start for the vacuum algebra argument.

## 2. The zero-energy projection of a Euclidean word

The closed supercharges and their adjoints annihilate $\mathsf E\mathcal H$ by [Charges](simple_charges.md) (7). By the cone this space consists precisely of the translation-invariant vectors. We show that the Lorentz action is trivial on it, that its vectors are even, and that the projection of a Euclidean word into this space is invariant under rotations of the word. The last conclusion at coincidences will only use the signed spin group.

First take an ordered point word with distinct time coordinates and positive times. Move it far enough in positive time to put it in a ball in that half-space which can be rotated about its center without reaching the plane. Such a translation does not change its $\mathsf E$ projection. Consider rotations in the plane of time and direction $l$ through angle $\theta$ with the spin action. Let $v(\theta)$ be the projected class of the turned word. It is a smooth vector even through time ties. In fact scalar products of the unprojected classes near any two angles are the separated Euclidean functions at the reflected and unreflected points, hence smooth. Applying difference quotients on both sides of this kernel proves norm differentiability of every order. All points in each word remain distinct.

Off the finitely many ties, in a fixed order, write the class by [Local relativistic fields (1)](simple_wightman.md) at Euclidean points. The real boost $U(\Lambda_\beta)=e^{i\beta K_l}$ acts on that tube vector by continuing the field and argument action (5) there. One direct verification is to apply the real translation and field covariance of (5) to smeared products, then use the positive-energy uniqueness argument of section 3 there to continue the two vector functions. Equivalently insert the band limits of the ordered real words. For small complex $\beta$ the transformed tube vector is norm holomorphic, in particular it gives all the real derivatives of the unitary orbit, which then belongs to every generator domain at this vector. At $\beta=i s$ the transformation is a Euclidean turn by $s$. Rotating about a different center differs by a translation which disappears on projection, and $\mathsf E$ commutes with all boosts. Thus off the ties
$$
                   v'=-K_l v,\qquad v''=K_l^2 v,\qquad
                 (\|v\|^2)''=4\|K_l v\|^2\ge0 .                     \tag{3}
$$
The squared norm is smooth across ties and periodic. It must be constant, so $v'=0$ on the open pieces and therefore throughout. At $2\pi$ the multiplier on the word is its grading sign by [Translations](simple_translations.md) (14). Hence odd words have zero projection. The assertion extends to all separated configurations by continuity. These words span a dense subspace before projection. It follows by closedness that $K_l=0$ on the entire zero-energy space. The three boost groups generate the connected covered Lorentz group. Rotations in Euclidean spatial planes have the same conclusion by the spatial action. In this argument extra positive time translations may be chosen separately at each configuration. The projected value is independent of them because $\mathsf E e^{-tH}=\mathsf E$.

For a compact product $F$, allow any translation putting it in positive time before defining $v(F)=\mathsf E[F]$. This is well defined by the semigroup and the spatial translations. By (3),
$$
                 v(RF)=v(F)
                    \qquad \text{for proper signed spin }R .         \tag{4}
$$
For separated words this follows by the rotations just proved and integration. To obtain (4) for a completed product, translate it to be strictly positive for the original and turned time axes, using two different initial translations if the normals are opposite. Approximate by separated words as in Completed products (1) **simultaneously** for these planes. With opposite parallel normals choose the offsets so both relevant planes in the original coordinates lie on the common bottom mesh with the product between them. The two positive distances may be taken arbitrarily large. The signed transformations intertwine the inner products for the two planes and preserve the completed prescription, so the two projection errors tend to zero. This proves (4) without a continuous rotation law for the specified subtraction at coincidences.

## 3. Bounded operators from vacuum multipliers

Here are the needed operator facts. On $\mathcal H_0=\mathsf E\mathcal H$ let $z_A=\mathsf EA\mathsf E|_{\mathcal H_0}$ for $A\in\mathcal P_{\rm loc}$. It is bounded by the energy estimates and $z_A^*=z_{A^\dagger}$. It is zero for odd $A$. For even $A,B$ apply locality to $A$ and the translate $B_x$ with
$$
       0\le x^0\le R,\quad 3R\le x^1\le4R,\quad 0\le x^2,x^3\le R .
$$
For large $R$ the supports are spacelike separated. On translation-invariant vectors the mean of $B_x$ is the mean of $U(x)$ applied to $B$ on these vectors. The latter translation mean converges strongly to $\mathsf E$ by the spectral theorem, since its multiplier is bounded by one and tends to zero away from zero four-momentum. Pair on both sides with vectors in $\mathcal H_0$, moving the other field onto the respective test vector. The limit gives $z_A z_B=z_B z_A$. Their generated von Neumann algebra $\mathcal M$ is abelian with cyclic vector $\Omega$ by cyclicity of the polynomial vectors. Therefore it is maximal abelian on $\mathcal H_0$.

Each $z\in\mathcal M$ extends uniquely by
$$
                  \widehat z A\Omega=A z\Omega .
$$
Indeed $\|Az\Omega\|^2=\langle z\Omega,z_{A^\dagger A}z\Omega\rangle\le\|z\|^2\|A\Omega\|^2$ by commutativity. This gives a bounded extension which commutes with translations and therefore with $\mathsf E$. Its restriction to $\mathcal H_0$ equals $z$ by testing on $\mathsf EA\Omega$, so it has the same norm. On the polynomial domain the definition gives commutation with fields. Extend to $\mathcal D_\infty$ by the graph core property and Point fields (2). These extensions preserve products and adjoints, the latter by using $z_{B^\dagger A}$ in matrix elements. Conversely a bounded operator commuting with translations and the fields on $\mathcal D_\infty$ restricts to an element of $\mathcal M$ by maximal abelianness and equals the indicated extension by cyclicity. This proves in particular that the extensions form a von Neumann algebra $\mathcal Z$. For weak closedness one can use the equivalent requirements of commutation with translations and the weak field equalities on the polynomial core, since translation commutation preserves all energy domains.

By section 2, the Lorentz representation acts as identity on $\mathcal H_0$. Covariance of the fields proves commutation with $\widehat z$ by testing on $A\Omega$. For a supercharge use $Q A z\Omega=[Q,A\}z\Omega$ by (10) of Point fields and the zero-energy result. The right side is $\widehat z Q A\Omega$. Graph closure proves $\widehat z Q\subset Q\widehat z$, also for the adjoints, since the polynomial vectors are a core for these charges by the energy estimate and spectral truncation. In a spectral presentation $\mathcal H_0=L^2(\Lambda,\mu)$, $\Omega=1$, $\mathcal M=L^\infty(\Lambda,\mu)$, every such $z$ is multiplication by a bounded function. This is the meaning of a vacuum multiplier here.

## 4. Iteration over the flux planes

If $\beta=0$, (2) holds. Induct on the number of nonidentity plane entries. Choose an axis $\mu$ incident to such an entry and a proper signed spin rotation $R$ carrying its positive normal to the time direction. For the form
$$
                   u(P)=w_\beta(R^{-1}P)
$$
the inequality (1) and the induction hypothesis give
$$
   |u((\mathcal R_4 F)G)|^2
       \le \langle[F],T_{\beta^{[\mu]}}[F]\rangle
                \langle[G],T_{\beta^{[\mu]}}[G]\rangle
       \le \|[F]\|^2\|[G]\|^2 .                                     \tag{5}
$$
Here the smaller-flux functionals are already invariant under proper signed rotations, as is shown in the induction step below. Their positivity when having no flux carrying $\mu$ is a hypothesis of (1), hence their multipliers in (5) are positive. Reversing reflection is intertwined by these proper signed rotations. If the two parities differ the right interpretation of the left side is zero for the physical even functionals. In fact (5) suffices without assuming this, since the resulting operator commutes with the grading by section 3.

There is by (5) a unique contraction $T$ with that sesquilinear form on $\mathcal H$. Translation invariance of $u$ gives commutation with spatial translations, and for $t>0$
$$
   \langle[F],T e^{-tH}[G]\rangle
              =\langle e^{-tH}[F],T[G]\rangle.
$$
Translate the entire Euclidean test by $-t$ in time. Similarly for the bounded slab insertion $A_\epsilon(f)$ of Point fields (4) we have
$$
       \langle[F],T A_\epsilon(f)[G]\rangle
                =\langle A_\epsilon(f)^*[F],T[G]\rangle .           \tag{6}
$$
Indeed translating by the slab thickness carries the middle field through the reflection plane, reversing its label and its position inside the slab when placed in the first argument. The full list order on the two sides agrees. This uses a bounded insertion of a **single** field between disjoint words. Translates of arbitrarily small spatial boxes in (6) are allowed. The point limits of Point fields section 3 commute with $T$ after sandwiching with positive heats, hence also on finite energy bands. Point fields (2) then gives commutation with the real smeared fields on $\mathcal D_\infty$. We conclude $T\in\mathcal Z$.

Now $u(P)=\langle\Omega,T[P]\rangle=\langle T^*\Omega,v(P)\rangle$, after any translation placing $P$ in positive time. This is invariant under the signed rotations by (4). Hence $w_\beta=u$, $T_\beta=T$, and the induction is complete. Returning to (1) for **any** $\mu$ gives (5) with $T_\beta$ on the left. Restrict to $\mathcal H_0$, where all operators are multipliers. The inequality gives $|T_\beta|\le T_{\beta^{[\mu]}}$ pointwise almost everywhere, by testing on indicators with the compensating phase in one factor. Extension preserves positive order by the star algebra property. This proves (2).

## 5. Finite Fourier transform, normalization and local content

The following extra conclusions use extra hypotheses, satisfied by the cut construction in [Flux reflection](flux_reflection.md). In coordinates with time axis $\mu$ write $\beta=(m,e)$ for the three transverse and three incident entries. Here $m$ denotes magnetic flux. Require positivity of the form for each temporal character sum
$$
    Z_{m,\chi}=|\Gamma|^{-3}\sum_{e\in\Gamma^3}
                                \overline{\chi(e)}T_{m,e}
                            \quad(\chi\in\widehat{\Gamma^3}).       \tag{7}
$$
It suffices to have reflection positivity for these combinations on the same axis, since (2) and (4) then give operator positivity. These positive operators sum to $T_{m,0}\le1$. In particular $T_{0,0}=1$ normalizes the temporal Fourier components at trivial magnetic flux. This reasoning does not imply that the $Z_{m,\chi}$ are projections.

Suppose that the vacuum numerators $w_\beta(1)$ are nonnegative, as they are with the physical massless integrals divided by the positive untwisted vacuum. Put $T_{\rm all}=\sum_\beta T_\beta$. By (7)
$$
        0\le T_{\rm all}\le|\Gamma|^6,\qquad
         1\le c=\langle\Omega,T_{\rm all}\Omega\rangle\le|\Gamma|^6 .
                                                                    \tag{8}
$$
Then the normalized full sum has vacuum vector
$\Omega'=c^{-1/2} T_{\rm all}^{1/2}\Omega$
and Hilbert space $p\mathcal H$ where $p=\mathbf1_{(0,\infty)}(T_{\rm all})$. In fact $[F]\mapsto c^{-1/2}T_{\rm all}^{1/2}[F]$ on the representatives of the new classes is an isometry with this closed range. The smeared fields, symmetries and supercharges on it are the restrictions of the existing operators, since the projection and the multiplier commute with them and preserve all energy domains. On spectral cuts the fields are determined by their heat sandwiches, or use (6) directly. Polynomial vectors with the new vacuum generate the indicated space in each energy graph topology. To see density, first use the range closures of $T_{\rm all}^{1/2}$ on each bounded energy band, then approximate preimages by the original polynomial vectors. This also works for the local generating family in section 3 of Local relativistic fields. The construction retains graded locality, the cone and the charge algebra. For the limits of local charge products apply the same bounded multiplier to (2) of [Localized charges](simple_local_charges.md).

Equation (2) applies to every permitted product, not just to the vacuum value. In particular linear identities on classes tested beside any fixed separated exterior are inherited, including the completed current laws. For (2) of [Physical BV](simple_bv.md) one first realizes the enclosing action and its contact expansion in the positive half-space, and tests against all separated negative-time words. The equality of their classes follows from density, so multiplication by $T_{\rm all}^{1/2}$ preserves it. The outer charges kill $\Omega'$. Hence the same $r_X$ give the source equation with the **new** connected functional, and [Finite source actions](finite_source_bv.md) apply without a change of the mixed ghost coefficient. Additional null relations after restriction are allowed.

If $\ker H$ is one dimensional, all multipliers are numbers and (8) gives exactly the original local functional. In general the result gives a bounded reweighting of the vacuum measure, possibly with some sectors removed. It does not compare Wilson lines winding around cycles or claim that the finite-volume fluxes were negligible.
## 6. Field detection and the running witness after changing weights

Assume now [Short distances](simple_short_distance.md), [Equations](simple_equations.md) and [Running](simple_running.md). Here is an extra check that (8) gives a nondegenerate local theory. It applies more generally to any positive $T\in\mathcal Z$ of finite norm with $\langle\Omega,T\Omega\rangle=1$. The new expectation is $\omega_T(F)=\langle\Omega,T[F]\rangle$ after translation to positive time. For any fixed list with the scaled disjoint supports of Short distances (3), write $F_q$ for that product and $s_q$ for the graded partition sum of its internal scalar cumulants from section 2 there. Place the support near the center of a **fixed** cell in positive time with its mirror in a separate cell. Then
$$
    \|[(F_q-s_q)]\|\le C P_q^C M_{0,q}^{-14/5},
    \qquad
    |\omega_T(F_q)-\omega_\infty(F_q)|
                   \le (1+\|T\|)\, C P_q^C M_{0,q}^{-14/5}.         \tag{9}
$$
Indeed in the reflected square remove the scalar cumulants separately on each side, using the connected expansion of Short distances section 2. More explicitly the multiplier of the internal scalar series on the right is inverted to form the subtracted array. Expand the original product with that series restored. Its empty remaining sublist is $s_q$ and canceled. Every other sublist on that side contains at least one remaining label, as does every surviving sublist on the reflected side. The two-cell estimate of that section therefore gives **two** factors $M_{0,q}^{-14/5}$ on the squared norm. The finitely many scalar factors and label sums cost powers of $P_q$. For odd fields use the full word reversal and the graded partition signs as in that estimate. This proves the first bound and the second follows by subtracting the same number in both expectations. The bound is uniform for lists with normalized profiles and labels as there, with constants depending on the list. Center positions can be moved by translations. One does not assume a small norm for a field at distance of order $a_q$ from the reflection plane.

It follows that the short-distance estimate with the same coordinate matrices $I_q$ holds after reweighting. A field may have a new constant. The singleton case of (9) controls that constant on these scaled tests, so subsequent centering leaves the limiting Gram matrices unchanged. The field kernel modulo the identity at any fixed top contains the original nulls by (2) and locality of the quotient. For clarity, a separated null field has zero point forms by testing on disjoint word vectors and Point fields (7), so its real operators vanish as well. On the other hand the rank of the two-point test of Short distances on a free complement still equals the dimension of that complement for large $q$. Applying the invertible $I_q$ as in Equations section 4 shows there can be **no additional** null dimension modulo constants. This gives equality for single-field kernels and nonzero currents, including the trace. It is stronger than a mere upper bound on the number of fields.

In Running (16) the scaled shapes and inverse separations also allow powers of $L_{q+1}$. This changes only the $P_q^C$ in (9) by the same crossover calculation there. The error remains negligible after multiplication by $h_q^4/\rho^2$ in the notation of that equation. Now restore the original factors by Running (17). Thus the positive limit of $T_{\rm log}^2 r^{-2}G(r)$ on the windows of Running (3), with $T_{\rm log}=\log(1/r)$, is unchanged. This assertion concerns the value of the mass correlation. Differentiation with respect to the coupling of an arbitrarily chosen vacuum multiplier has not been used.

## 7. Consequence for a center anomaly

For one simple group suppose also that the discrete rotation $r$ of [Center](center.md) (3) acts on the prescription and
$$
                w_\beta(rF)=e^{-2\pi i P(\beta)}w_\beta(F).         \tag{10}
$$
It is unitary in the untwisted space, preserves its vacuum, commutes with reflection in the antilinear sense, and acts by $U_r[F]=[rF]$. Then
$$
             U_r^{-1}T_\beta U_r=e^{-2\pi i P(\beta)}T_\beta        \tag{11}
$$
by applying (10) to the cut form. In particular, the vacuum multiplier must carry the anomaly if any local signal from that sector remains. A nonzero $T_\beta$ with nontrivial phase requires a nontrivial action on the space of vacua, because restriction to $\mathcal H_0$ is faithful. Positivity of a saturated probe on a **finite** torus, as in [Chiral sectors](simple_chiral.md), does not prove that $T_\beta$ is nonzero in this limit.

The discrete weights $e^{-2\pi i k P(\beta)}$, $k\in\mathbb Z$, give $U_r^{-k}T_{\rm all}U_r^k$ with the same normalization in (8). They yield unitarily related local theories with the corresponding rotation of fields. For more general discrete weights that are temporal characters at fixed magnetic flux, (7) yields positivity, but the nonvanishing of their normalization needs a separate check.
## 8. An example of the inequalities alone

To see why normalization separately in every flux would be a mistake already at the level of these inequalities, take a cyclic center of order $n$ and a uniform measure on labels $\lambda=0,\ldots,n-1$. In an orientation convention with phase $e^{-2\pi i\,\mathrm{Pf}(\beta)/n}$ put
$$
             T_\beta(\lambda)
                  =\exp\{-2\pi i\lambda\,\mathrm{Pf}(\beta)/n\},
 \qquad \mathrm{Pf}(\beta)
     =\beta_{12}\beta_{34}-\beta_{13}\beta_{24}
                                      +\beta_{14}\beta_{23}.
$$
Each temporal-character sum in (7) is an indicator, since the Pfaffian is linear in the three incident entries at fixed transverse flux. All $T_{\beta^{[\mu]}}$ are one, so (2) holds. Translation of $\lambda$ by one implements (11) in the corresponding convention. When $\mathrm{Pf}(\beta)=1$ modulo $n>1$ the mean of $T_\beta$ is zero, yet the insertion $e^{2\pi i\lambda/n}$ gives one. The full sum is $n^3\gcd(n,\lambda)^3$ on the label $\lambda$, by summing the incident entries first. This is a **model of the constraints**, without an identification of these functions or these vacua with the physical ones. [Finite tests](check_flux_reflection.py) include composite $n$ as well.
