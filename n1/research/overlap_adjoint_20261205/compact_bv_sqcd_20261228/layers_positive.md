# Positivity on the full finite stack

Take [the finite-layer action (1)–(3)](layers.md), including its normalization, on any even rectangular box. Use the hypotheses of [Heat action section 1](heat_action.md) on the bosonic data and $\mathcal M$. A smooth onsite matrix with polynomially bounded derivatives in place of a polynomial works here as well, provided it has the same symmetry, covariance and complex conjugation convention. Write $r$ for the total number of real colors and $\mathcal V$ for the volume.

## 1. Statements

For each color $a$ use its own functions $p_a,q_a$ of Layers. Define
$$
        R_0=\operatorname{diag}_a\left(q_a(3)^2/p_a(3)^2\right),
 \qquad z_{\rm lay}=\left(\prod_a p_a(3)^4\right)
     \int e^{-V_s(\phi)-8\|\phi\|^2}
             |\det(1+R_0\mathcal M(\phi))|^2\,d^{2n}\phi .            \tag{1}
$$
Assume $z_{\rm lay}>0$, for example for the SQCD Yukawa matrix with $\mathcal M(0)=0$ and finite continuous potential. The following hold at fixed bare data.

* The interacting integral on **all** open-half fields is reflection positive for bond reflections in each coordinate axis. This includes the ordinary independent Grassmann coordinates on every layer. No Wick correction to the reversing reflection is needed here.
* With $w_0=\int W(g)\,dg$ the undivided partition function satisfies
$$
        0<(w_0^6 z_{\rm lay})^\mathcal V\le Z\le C^\mathcal V .       \tag{2}
$$
* On each transverse box there is a self-adjoint Hilbert–Schmidt row transfer $\mathsf T$ with $Z_n=\operatorname{Tr}\mathsf T^n$ in the remaining direction. In particular [Row transfer (4)–(5)](heat_transfer.md) holds with the new constants. [One-step positivity](layers_transfer.md) gives conditions for the additional property $\mathsf T\ge0$.
* At fixed layer counts the local thermodynamic limits and all marked BV identities of section 5 below exist on common subsequences. No small gauge coupling, heavy mass or expansion in the number of layers is used.

## 2. The cut inside the extended exterior algebra

Use the time frame of [Plane section 2](../overlap_gram_plane_dec25.md). Put
$$
 S=C\gamma_4,\qquad R=\gamma_4\Gamma,\qquad
               P^{(4)}_\pm=(1\pm\gamma_4)/2 .
$$
Here $R^T=-R$, $R^2=-1$, $S=JR$, $S^T=S$, $S^2=1$. Reflect the arguments of all site fields, conjugate all coefficients, use the physical reflection on the gauge and scalar variables and reverse products. On columns the rule is
$$
      \Theta\eta=S\eta,\quad \Theta\chi=S\chi,\qquad
      \Theta\bar b_j=-R b_j,\quad \Theta b_j=R\bar b_j .             \tag{3}
$$
It is an involution. Use the actual spin sign changes moving the AP cut to the exit. These leave all onsite terms and integration volumes invariant.

The reference Berezin pairing on a reflected half is the conjugate pairing. Indeed the top-degree reversal has sign one on the total multiple of four odd coordinates, and the determinants in (3), including the exchange of the two $b$ columns, are one. A permutation of entire sites is even. The spin action with the crossing terms removed is a sum of two reflected parts. For the first line of Layers (1) this follows from $S^T C S=-C$, the exchange of the chiralities, $R^T J R=J$ and
$$
             \Theta(\bar b_1+J b_1)=S(\bar b_1+J b_1).
$$
The $-i$ term uses the minus sign of reversal of two odd entries as well as scalar conjugation. Reversal and exchange of layer species preserve the antisymmetric neighboring difference. For an interior Wilson term, applying (3) to $\bar w^T H w$ gives the reflected matrix $-R H R^\dagger$ with the geometric reflection of sites understood, since $H^\dagger=H$. This is the actual reflected Wilson matrix. Indeed $R$ reverses $\Gamma$ and $\gamma_4$ by conjugation and preserves the other three $\gamma_\mu$. The reflected time hop is reversed. The summed mass term is preserved by the same argument as [Positivity section 2](heat_positive.md).

Take a real orthonormal basis $v$ of $\operatorname{ran}P^{(4)}_-$, with each real color basis understood. Use the two positive-row letters
$$
              Z=\sqrt{2r_j}\,v^T w_j\quad\text{or}\quad
                   \sqrt{2r_j}\,v^T\bar w_j .                       \tag{4}
$$
At identity transport the entry crossing in the exponent is exactly $\sum (\Theta Z)Z$. In the first term the negative-to-positive coefficient is $-R P^{(4)}_-=-\Gamma P^{(4)}_-$; the second gives its adjoint with the Grassmann permutation. At the exit use $P^{(4)}_+$ instead. The identity $-R P^{(4)}_+=+\Gamma P^{(4)}_+$ includes the AP minus for this opposite crossing. Real orthogonal matrices act on the corresponding color indices for arbitrary link values.

The exponential of the crossing term uses an ordinary exterior basis on these labels. A product of distinct factors $(\Theta Z_i)Z_i$ equals $(\Theta Z_I)Z_I$ for the increasing product $Z_I$ by reversal. With a real link matrix the minors implement the exterior powers of its action. This gives a finite-dimensional Hilbert space for the crossing spin variables. Tensor it with the tangential gauge and scalar Gram spaces of Positivity section 2. Integration of all crossing links gives the projection onto invariants of the product of the row gauge groups. The two cuts use distinct tensor slots, also at period two.

For an open-half polynomial $F$, after expanding the two crossings the integrand with $(\Theta F)F$ groups into reflected products of half polynomials. The order reversal accounts for signs even at odd parity. With the projections, integration gives the squared norm of the corresponding half vector. This proves the first assertion. Rotate the spin frame by a proper signed permutation for any other chosen time direction.

## 3. Denominator

Use on each boundary the invariant constant gauge vector, degree-zero scalar vector and **empty exterior** crossing vector. Their product is unit, including the two coincident-end geometries of period two. Keeping this rank-one projection at the AP exit gives the open lower bound in [Positivity (3)–(4)](heat_positive.md). The same open Hankel argument works here directly since the finite boundary spaces at a given transverse box do not depend on the open lengths. It shortens each open slab to one row, with the two end caps and the original Wilson diagonal. On such a shortening leave the entire layer direction intact.

After the four shortenings the gauge cost is $w_0^{6\mathcal V}$, the scalar cap at the remaining site is $e^{-8\|\phi\|^2}$, and $H=3\Gamma$. To evaluate the spin factor, (4) of Layers gives a scalar principal $D$ for each color with value $d_a=p_a(3)^2/(p_a(3)^2+q_a(3)^2)$. Its centered covariance is $(d_a^{-1}-1)C$, using both $\eta$ and $\chi$. This ratio is the diagonal of $R_0$. The empty spin factor is $\prod_a p_a(3)^4$. The centered mass exponential contributes $|\det(1+R_0\mathcal M)|^2$. One can see this by the skew Gaussian determinant identity separately on the two chiralities. Each symmetric chiral mass is paired with the two-by-two skew spin matrix. The square root of the doubled determinant is the polynomial with constant term one. This works by continuity when an entry of $R_0$ vanishes. It proves (1)–(2) on the lower side.

For the upper side the coefficients of each local spin factor have finite absolute sum with fixed polynomial growth in the site scalars. Use the product bound for this sum in the exterior algebra. Each local term in (1) of Layers can be exponentiated on its own finite support, since these are even Grassmann elements. Interactions on links have uniformly bounded coefficients at fixed steps, and the number of terms is at most a fixed multiple of the volume. The scalar hopping weights cost at most one and all required scalar moments exist. This proves the extensive upper bound. Later [layer refinements](layers_refinement.md) give constants uniform under subdivision at bounded total length.

## 4. The row operator

For a positive time bond use just the entry basis of (4) and write $Y=\Theta Z$ on the same row, without moving the site. At the last bond use the explicit AP factor $(-1)^{|I|}$ in that orientation. In the row exterior algebra denote by $I_{\rm row}$ the Berezin integral with all spin factors in the row, omitting temporal hops but keeping $3\Gamma$. Include (2) of Layers for the row. At fixed row links and scalar values set
$$
                M_{I,J}=I_{\rm row}\big(Z_I\ Y_J^{\rm rev}\big) .   \tag{5}
$$
Here $Y_J^{\rm rev}$ is the decreasing product on the outgoing labels. Under (3), $M_{I,J}=\overline{M_{J,I}}$. Tensor it with the rank-one operator of the real boson boundary vector on that row. Multiply by the nonnegative interior face and scalar weights, integrate over the row's tangential links and sites, and compress by the boundary projection on both sides. This is $\mathsf T$. It is self-adjoint, in fact trace class at fixed transverse sizes and finitely many layers. The integrated trace norm is finite by the same polynomial estimate and bounded norms of the boson vectors.

To check the ordinary trace, write the ordered product around the circle starting with the outgoing reversed string on the first row, then the incoming string on the second row, and so forth. Move the last incoming string on row one to the front. The total number of crossing letters is even, so the sign is $(-1)^{|I_{\rm last}|}$, exactly canceling the AP sign. The weights in the row are even. The resulting row integrals are (5) with the link projections, giving $\operatorname{Tr}\mathsf T^n$. Thus for even lengths the pressure proof of Row transfer applies. Hermiticity alone suffices for this conclusion.

## 5. Marked equations at fixed layer counts

With the cut proof above [Sparse measurements (2)](heat_sparse.md) holds using a constant from the new extensive estimates and with any fixed local Grassmann markings. In that proof the measured crossing values now act on finite exterior spaces. For the absolute estimate first separate the local factors of the exponent as in section 3. Onsite insertions, including ones which replace the onsite mass integral, can be charged by their integrated coefficient norms. Measured scalar values incur only the corresponding polynomial weight and $e^{-V_s}$. Reversed copies have uniformly bounded coefficient costs, as one can take a fixed Hilbert norm in the finite site exterior algebra preserved by (3) and the spin frame changes, paying a constant at each changed site. The argument with the incident vertex counts applies unchanged.

Consequently the proof of [Local limit (1)](heat_local.md) is finite range here. All link derivatives of the spin exponent are supported on the actual differentiated links. Scalar and gauge derivatives are treated with the same moment bounds and the collar lemma when needed. This gives simultaneous smooth local limits with polynomially weighted total variation along subsequences, including every ordinary marked product on the extended variables. Translations, gauge invariance and reflection positivity pass on local tests. The time shift is a self-adjoint contraction, with the possible additional sign conclusion of [One-step positivity](layers_transfer.md).

For BV use (2) of [Heat BV](heat_bv.md) with **each** $b_j,\bar b_j$ in place of the extra $\xi$, transformed by the gauge ghost and inert under $Q_z,P_\tau$. All are independent odd coordinates, with independent even antifields. The principal spin equation is
$$
   E_\eta=\tfrac12 C\eta-i(\bar b_1+Jb_1)+\partial_\eta^L\mathcal Y,
$$
and the spin part of a gauge force is $2\sum_j r_j\bar w_j^T(\delta H)w_j$. Every new equation and every derivative has finite range. The weighted master equation, consistency and rigid restriction are [Heat BV (6)–(10)](heat_bv.md) with these replacements. In particular all **separately marked** equations in this action survive the fixed-spacing thermodynamic limit, including their diagonal terms. Restriction of all layer antifields to zero and the fiber integral (4) of Layers commute with the density differential. In the physical force the derivative of the whole factor $\mathcal C_{\boldsymbol r}$ must then be retained. Multiple insertions after elimination have the corresponding conditional Gaussian contractions. The local lift does not give an estimate on arbitrary unrelated products of the separate eliminated terms.

[The full row checks](check_layers_positive.py) compare the two-channel formula with direct spin integration.
