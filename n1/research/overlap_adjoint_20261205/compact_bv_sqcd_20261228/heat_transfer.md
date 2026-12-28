# A row transfer and the thermodynamic pressure at finite heat length

This is a second proof of the lower bound of [Positivity](heat_positive.md). It also gives a thermodynamic limit at **fixed** lattice spacing, bare parameters and heat lengths, with arbitrary even side lengths tending to infinity. We use its hypotheses including $z_*>0$. For this result every color space and representation is fixed. The continuum limit is a different question.

## 1. Transfer formula

Fix a time axis, transverse volume $B$ and transverse lengths. Use ordinary trace. There is an even self-adjoint Hilbert–Schmidt operator $\mathsf T$ on a row boundary space, depending only on the transverse data and local parameters, such that for every even $n\ge2$
$$
                   Z_n=\operatorname{Tr}\mathsf T^n
                                  =\|\mathsf T\|_n^n .              \tag{1}
$$
Here $\|\cdot\|_n$ is the Schatten norm. The ordinary trace includes the effect of the **AP** spin seam. No assertion about nonnegative spectrum of $\mathsf T$ is needed. We give the construction and signs explicitly. A representation only by a norm on two equal halves would not imply the size comparison in (1).

Use the spin notation of [Plane (3)–(5)](../overlap_gram_plane_dec25.md). The transfer is in a physical time direction. We use a second variable $s\in[0,1]$, called heat time, with the full heat lengths $u_b$ included in the generator. Expand the heat exponential of (5) of [Heat action](heat_action.md) in Duhamel order in the physical time hoppings. The unperturbed generator on one row is
$$
                A=d\Gamma(u H_{\rm row}),
$$
where $d\Gamma$ is the sum over occupied one-particle slots, $H_{\rm row}$ keeps the Wilson diagonal $3\Gamma$ and only the tangential hops. On the row use $\Theta_p$ of Plane with the time reflection suppressed in its site label. It is an antilinear multiplicative involution. $A$ is fixed by it, since the tangential and diagonal terms transform as the interiors in Plane, with vanishing extra trace. The onsite mass exponential is fixed at each real scalar input by Positivity section 2. Write $\mathcal P_{\rm row}$ for the initial vector. The row matrix element with the filled bra and $\mathcal P_{\rm row}$ goes to its complex conjugate under $\Theta_p$. Indeed the initial vector is $e^{Y_{\rm row}}\Omega_+$ with the even onsite $Y_{\rm row}$ of Plane section 3 fixed by $\Theta_p$. The filled expectation has the same property.

On a row choose the basis of the entry channel in (4) of Plane, using $v_j=(1-\gamma_4)e_j/2$. Include the two operation types and $\sqrt{u_b}$ in
$$
        E_j=\sqrt{u_b}\ a(v_j)\ \text{or}\ \sqrt{u_b}\ a^\dagger(v_j),
        \qquad F_j=i\Theta_p E_j .
$$
The index $j$ also includes site, spin and color. The crossing from row $j_0$ to row $j_0+1$ in positive order is a sum of $F_i$ at $j_0$ times $E_j$ at $j_0+1$, with the link's real orthogonal matrix in the two color indices and identity on the remaining indices. This follows from the **entry** block of Plane (5). At the last crossing multiply by minus one per event for the AP sign. This convention uses one basis for all forward crossings. In particular $\Theta_p E_j=-iF_j$, $\Theta_p F_j=-iE_j$. The factor $\sqrt{u_b}$ commutes with the color action.

The spin boundary Hilbert space is the orthogonal sum, over $k\ge0$, of the $L^2$ spaces on
$$
                   0<s_1<\cdots<s_k<1
$$
with Lebesgue measure and $k$ ordered channel indices. The empty simplex has measure one. Use the tensor product with the tangential-link and scalar Gram spaces of Positivity section 2. These coordinates have real forms since the kernels are real. At every bond between rows integrate its crossing links by the orthogonal projection $P$ onto simultaneous gauge invariants on this boundary space, using their tensor actions on each string. These unitaries are real in the indicated bases. The projection preserves the parity of $k$.

## 2. The signed row kernel

Write $\alpha,\beta$ for the ordered incoming and outgoing strings with lengths $k,l$. Form a row matrix element $M(\alpha,\beta)$ as follows at fixed row gauge and scalar data. Insert $E$ on the incoming events and $F$ on the outgoing events. Place the merged list in increasing heat order from left to right with the row evolutions between them, using $e^{s_1 A}$ first and $e^{(1-s_{\rm last})A}$ last. Place the onsite interaction at the far left and take the matrix element from $\mathcal P_{\rm row}$ to the filled bra. Equal times have measure zero. In the unmarked integral $M$ vanishes unless $k+l$ is even. Put
$$
       c(\alpha,\beta)=\#\{(i,j):s_i^\alpha>s_j^\beta\},\qquad
       g(l)=l(l-1)/2.
$$
Use the kernel
$$
                   (-1)^{g(l)+c(\alpha,\beta)} M(\alpha,\beta)       \tag{2}
$$
times the rank-one real bosonic kernel from the row's two identical boundary Gram vectors. Multiply by the gauge and scalar weights for the row interior and integrate over all row fields. Denote the resulting kernel by $T_0$. With $\mathsf T=P T_0 P$ this specifies the claimed operator.

**Hermitian property.** At real bosonic data
$\overline{M(\alpha,\beta)}=(-i)^{k+l}M(\beta,\alpha)$.
This follows from the row involution, which does not reorder the merged list. Since
$$
              g(k)+g(l)+c(\alpha,\beta)+c(\beta,\alpha)
                         =g(k+l)\equiv(k+l)/2\pmod2
$$
for even $k+l$, the kernel (2) is Hermitian pointwise off the time coincidences. The interior weights are real and the endpoint vectors give the real symmetric factor. The same holds after integration and projection.

**Convergence.** For fixed row the operator norm of each event is bounded by a constant and the row evolutions together cost at most $\exp(\|A\|)$. The onsite exponent is bounded by the product of fixed polynomials in the scalar norms. The Gaussian Gram vector has norm one, the gauge vector has bounded norm, and the row integral of the polynomial weights is finite. Thus the Hilbert–Schmidt norm squared is at most
$$
                 C_B\sum_{k,l\ge0}\frac{D_B^{k+l}}{k!\,l!}<\infty .
$$
The constants here can depend on the transverse sizes. The same summability gives absolute convergence of the integrated Duhamel expansion for a fixed number of rows. There are only finitely many edges and channel labels per row. One may first use finite channel counts, evaluate bosonic products by their bounded Gram kernels, and then take the Hilbert–Schmidt limit in traces of at least two factors.

**Ordering around the circle.** In the full Duhamel expansion order the crossing events first in increasing heat time. An event on bond $i$ contributes the pair $(F_i,E_{i+1})$ of odd operators. All the intervening row evolutions and the unmarked site interactions are even. To factor into rows preserve the order within each row and collect odd-operation signs as follows.

1. For the sign calculation group the pairs by increasing bond $1,\ldots,n$, preserving the order within each bond. A permutation of whole pairs has even sign. If a row is touched by two bonds, the required order inside it is the original time order. It will be restored when merging the two lists. This is calculation of a permutation sign on positions, not an exchange of operators on the same site.
2. For bond $i$ with $k_i$ events, placing its outgoing list before its incoming list costs $(-1)^{g(k_i)}$. Move the incoming list for row 1 from the end to the beginning. It crosses $2\sum_i k_i-k_n$ odd positions, so costs $(-1)^{k_n}$. This cancels exactly the seam sign of the last bond.
3. At each row the incoming list now precedes the outgoing list. The stable merge which restores the time order costs $(-1)^{c(\alpha,\beta)}$. This gives precisely the product of (2) on the rows. Factorization of the matrix elements with the paired bra and initial vectors incurs no extra sign since these states are even in each row.

The partition of the product of ordered simplices by the relative order of the different bond lists recovers the full Duhamel integral. With the bosonic hopping Gram kernels and the common Haar projections the result is the cyclic contraction $\operatorname{Tr}(T_0 P)^n=\operatorname{Tr}\mathsf T^n$. For $n=2$ keep the two different bonds in the event labels. This proves (1).

## 3. Pressure and the lower bound

Let $e$ be the gauge-invariant product of the constant gauge vectors, the degree-zero scalar vectors and the empty heat string of Positivity section 3. It has norm one. Its matrix element $\langle e,\mathsf T e\rangle$ is exactly $L_1$ there. For every even $n$,
$$
       |\langle e,\mathsf T e\rangle|
             \le\|\mathsf T\|_{\rm op}
             \le\|\mathsf T\|_n=Z_n^{1/n}.                         \tag{3}
$$
Repetition in the other axes gives (2) of Positivity by the onsite computation there. This argument also shows that the transfer is nonzero under its nonvanishing condition.

Write $p(\boldsymbol n)=\log Z_{\boldsymbol n}/\prod n_i$. At fixed transverse sizes (1) gives $p=B^{-1}\log\|\mathsf T\|_n$. The norm of a singular-value sequence in $\ell^n$ is nonincreasing in $n$. In particular the pressure is nonincreasing in **each** even side by using that axis as time. It is bounded below and above independently of the sizes by Positivity. Hence
$$
            p_\infty=\lim_{\min_i n_i\to\infty} p(\boldsymbol n)
                       =\inf_{\boldsymbol n\ \mathrm{even}}p(\boldsymbol n)
              \in [\log(w_0^6 z_*),\log C] .                       \tag{4}
$$
Indeed choose a box within any prescribed positive error of the infimum and then increase all its sides. The order of the four even limits and the aspect ratios do not matter. For a fixed transverse box the limiting value in that axis is $B^{-1}\log\|\mathsf T\|_{\rm op}$. If $R=\|\mathsf T\|_{\rm op}$, the estimate
$$
       0\le p(\boldsymbol n)-B^{-1}\log R
                       \le (nB)^{-1}\log(\|\mathsf T\|_2^2/R^2)
$$
follows by removing $n-2$ powers of each singular value. Both $\log\|\mathsf T\|_2^2=\log Z_2$ and $\log R$ have absolute size $O(B)$ by the two extensive bounds and (3). Therefore
$$
       0\le p(\boldsymbol n)-p_\infty
             \le 2\log\!\left(C/(w_0^6 z_*)\right)\sum_{i=1}^4 n_i^{-1}.
                                                                    \tag{5}
$$
To obtain (5), compare with any larger box one axis at a time, using the previous estimate uniformly in the transverse box, and then take the larger sides to infinity. This is a fixed-bare-data result; in particular $\log C$ can grow with the heat lengths.

Equation (5) does not require an analysis of the eigenvalue multiplicities or a mass gap. It gives no uniqueness of the limiting local state. [The checks](check_heat_transfer.py) test the ordered row signs against direct exterior products, the row involution with complex masses and the size formulas.
