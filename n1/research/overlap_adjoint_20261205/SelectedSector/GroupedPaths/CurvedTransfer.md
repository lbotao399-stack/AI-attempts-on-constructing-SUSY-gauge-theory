# The occupied transfer at the plaquette area scale

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · adjoint overlap C17, C18 · U1.U03 and U1.U04. Li Botao, operator. OpenAI Codex GPT-6 /root, 30 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/546580d2775ef21dafd634b934e7142e15d066cb). This is an analytic proof. The [Lean comparison](NativeTransfer.lean) has a smaller domain.

## 1. Claim

Use the actual box of [chain (7)](../../overlap_occupied_chain_dec24.md) or the auxiliary smooth column of [bands (1)](../../overlap_occupied_bands_dec24.md), with their respective wave factors. Keep the full band at accumulated width $M$, the block width $L$ and the paired volume elements of [rectangular (1)–(8)](../../overlap_occupied_determinant_dec24.md). Both widths are the original odd widths. All constants below are independent of the two widths, the periods and the common spin character.

Let $\delta$ bound the fundamental operator-norm plaquette defects of the fine field. On each coarse bond compare the actual coarse transporter with the ordered straight fine transporter. Write $\varepsilon$ for a uniform operator-norm bound on these differences plus the absolute deviation from one of the optional scalar wave multiplier. The spin signs are those of the same flat spin line on the cover. Use the connected length norm of [curvature §1](../../overlap_occupied_curvature_dec24.md). The incoming quaternionic matrix $B$ is the actual graph multiplier in rectangular (3). At a common rate $0<a\le c_0/L$, suppose
$$
      L^2\delta+\varepsilon+L\|B-1\|_a\le c_1 .                     \tag{1}
$$
Here $c_0,c_1>0$ are absolute sufficiently small constants. For a scalar multiplier only its actual single-column read is charged. A field-dependent multiplier would also require its own length bound. All empirical and auxiliary columns retain their original, distinct paths.

Then the original occupied compression $A$ is an isomorphism, $\|A^{-1}\|_{\rm op}\le CL$, and $\lambda>0$. In the matrix bounds below the letter $M$ for the internal contraction in rectangular (6) is expanded as $BKA_F$ to keep it distinct from the accumulated width. For $K,T$ the two rows of $A^{-1}$,
$$
\begin{aligned}
 \|BKA_F\|_a+\|1-BKA_F\|_a &\le CL,\\
 \|Y\|_a &\le C\big(L^2\delta+\varepsilon+L\|B-1\|_a\big).
\end{aligned}                                                       \tag{2}
$$
For $E_h=BKA_GH$ and $E_p^\dagger=TA_F$ the sums with a fixed fine root are at most $CL^{-3/2}$, those with a fixed coarse root at most $CL^{5/2}$. The real logarithm of the unmodified $\lambda$ has a connected expansion with absolute weighted sum at each diagonal root at most $C(1+\log L)$. Each fixed number of link derivatives has a summable expansion at a smaller rate, with constants allowed to depend on $L$, the order and the given graph derivative bounds. For derivatives use the link and graph regularity of curvature §1.

In particular the common cap $\delta\le c L^{-2}$ on all defects and the graph suffices. The proof is local to a compatible pair. No path change is made on a measured field outside the cap.

## 2. Two end weights and one product

In the proof of the matrix estimates multiply each absolute row summand from coordinate $j$ to coordinate $i$ by $d_j/d_i$ and each column summand by $d_i/d_j$, where $d_i=1$ on fine slots and $d_i=L^2$ on coarse slots. This is an estimate on the original entries. For both directions the intermediate weights telescope. Adjunction interchanges the estimates. Their geometric mean bounds the operator norm by Cauchy–Schwarz, since
$$
 |(Wv)^i|^2
 \le
 \left(\sum_{\substack{j\\\mathrm{column\ slots}}}|W^i{}_j|\,d_j/d_i\right)
 \left(\sum_{\substack{j\\\mathrm{column\ slots}}}|W^i{}_j|\,d_i/d_j\,|v^j|^2\right).
$$
Here the displayed coordinate sums are for the supplied weighted Cauchy–Schwarz estimate. Below a bound on a block means both weighted sums, with the exponential of the connected length included. For a free coefficient on a fine displacement $z$ the first moment includes $|z|_1$.

Use $\mathcal V$ of curvature §2 with the same increasing axis order for every lifted displacement, after resolving the two offsets in a cell. For successive fine displacements $z,w$ it takes exactly
$$
       \sum_{\substack{1\le\mu<\nu\le4\\\mathrm{axis\ pairs}}}
                                  |z_\nu|\,|w_\mu|
                  \le |z|_1 |w|_1
$$
swaps in the following reduction. Move the second block on axis $\mu$ in front of all remaining later axes of the first word. Coalesce the two blocks on that axis, cancelling opposite steps at their common boundary. Continue in increasing order. Each swap costs at most $2\delta$ on adjoint color. The fundamental difference of the two routes around one square has precisely the fundamental plaquette norm by unitarity. Conjugation on the adjoint is the difference of two unitary multiplications, giving the factor two. Spin signs agree on the lift, even when a route winds. See [RouteArea](RouteArea.lean) and [RouteDefect](RouteDefect.lean) for the corresponding edit program and the Frobenius-cap version.

In the product subtract the direct lift of the free convolution **after** contracting the intermediate color. The two original routes and the direct one read at most $2(|z|_1+|w|_1)$ links altogether, with a connected union. No filling square is a read. Thus for any two free matrices the weighted error in their lifted product is at most $C\delta$ times the product of their first moments, taken at rate $2a$. Both orders are valid. Zero displacement on either side has zero cost. The equality with the free convolution uses the integer sum $z+w$ before periodization. Absolute convergence justifies every regrouping, including on periods shorter than a support. See [LiftComposition](LiftComposition.lean), [LiftRows](LiftRows.lean) and [ReadRoutes](ReadRoutes.lean).

## 3. A square matrix for the rectangular inverse

Use $\mathcal P=P\oplus(1-H)$ and $R=(A_F B,A_G)$ of curvature (4), so that $R\mathcal P$ extends $A$ by zero. For the estimates multiply fine rows and fine columns by $\sqrt L$ and leave coarse rows and columns intact. On the full target and source, respectively, this gives the auxiliary matrices
$$
 \widehat A=
 \begin{pmatrix}\sqrt L&0\\0&1\end{pmatrix}
 R\mathcal P
 \begin{pmatrix}\sqrt L&0\\0&1\end{pmatrix},
 \qquad
 \mathcal D=
 \begin{pmatrix}
       0&\widehat A\\
       \widehat A^\dagger&1-\mathcal P
 \end{pmatrix}.                                                      \tag{3}
$$
The right multiplier commutes with $\mathcal P$. On the omitted source directions $\mathcal D$ is the identity. On the other directions it exchanges the target and the projected source. Invertibility of $\mathcal D$ gives both surjectivity and injectivity of the original compression. The lower left block of its inverse takes values in $\operatorname{ran}\mathcal P$. Multiplying it on both sides by the same two diagonal factors in reverse order gives $(K,T)^{\rm T}$, the column of the two inverse rows. The correction for the determinant is computed in §7.

First take the free symbol with $B=1$ and the prescribed column, using $p$ for coarse momentum. In the orthonormal alias basis of [ends (1)–(3)](../../overlap_occupied_ends_dec24.md), for target entries $f,g$ and inverse entries $u,w$,
$$
\begin{aligned}
 \|w\|&\le C(\sqrt L\|f\|+\|g\|),&
 \|u_+\|&\le C(\|f\|+L^{-1/2}\|g\|),\\
 \left(\sum_{\substack{l\ne0\\\mathrm{aliases}}}\|u_{-,l}\|^2\right)^{1/2}
   &\le CL\|u_+\|,&
 |t_0|\|u_{-,0}\|&\le
 \|g\|+\|w\|+CL^{-1/2}
 \left(\sum_{\substack{l\ne0\\\mathrm{aliases}}}\|u_{-,l}\|^2\right)^{1/2}.
\end{aligned}
$$
The first two estimates use the full pole cancellation in ends (3) and $\|S\|\le C/\sqrt L$. The last two use the nonprincipal graph bound and the last target equation. Since $|t_0|\ge c/\sqrt L$, $\|u\|\le C(L\|f\|+\sqrt L\|g\|)$. The free inverse blocks therefore have operator bounds
$$
                C\begin{pmatrix} L & \sqrt L\\ \sqrt L & 1\end{pmatrix}.
$$
At zero the same estimate follows by continuity of the fixed-size doubled matrix and the uniform lower singular bound off zero. Thus the free $\mathcal D_0$ in (3) has an absolute gap about zero and norm at most $CL$.

On a fixed complex strip in $p$, use reflected continuation of every adjoint. In alias coordinates $\mathcal D_0$ has first derivatives bounded independently of $L$. Indeed the fine diagonal contains $L$ times a block of $P_M((p+2\pi l)/L)$, and differentiation cancels $L$. For the cross terms use
$$
 \sqrt L\, |t_l|\le C
 \prod_{\substack{\mu\\\mathrm{axes}}}(1+|l_\mu|)^{-j},
 \qquad j=1\ \text{or}\ 4 ,
$$
on a fixed strip by ends (2), the square sum of this bound, and Cauchy on a smaller strip. The coarse projection has the fixed strip of bands §2. The phase from the true offset is included in $t_l$. For real $\tau$, perturbing from a real point by less than half the gap gives
$$
       \|(\mathcal D_0(p)-\mathrm i\tau)^{-1}\|_{\rm op}
                                     \le C/(1+|\tau|)                 \tag{4}
$$
on a common strip. This perturbation is taken in the alias basis. The two transformations back to cell offsets introduce bounded diagonal factors on the strip. Their effects on absolute sums are included next.

## 4. Absolute rows of the free resolvent

We prove that both weighted sums of the direct lift of the resolvent in (4) are bounded by $C/(1+|\tau|)$ at rate $c/L$, and the first moments by $CL/(1+|\tau|)$. An operator bound on the full alias space alone would lose powers of $L$ in these assertions.

### 4.1. Diagonal part in the fine aliases

At fine momentum $q$, let $\pi_+$ extract the plus entries. The fine block of (3) consists of the off-diagonal maps $L\pi_+ P_M(q)$ and its adjoint, with $1-P_M(q)$ on the fine source diagonal. The square of the off-diagonal matrix is
$$
 L^2\frac{1}{1+v_M(q)\cdot v_M(q)}
                     \begin{pmatrix}1&0\\0&P_M(q)\end{pmatrix}.
$$
Indeed the top block follows from bands (3), and the other from the equal nonzero singular values on the occupied graph, with continuity at zero. On the real torus the scalar factor after $L^2$ is between $c|q|^2$ and $C|q|^2$, with distance measured to zero on that torus. This follows from the principal pole and bounded remainder in bands (5), then the uniform graph bound away from zero. It is analytic on a fixed strip, vanishes to second order at zero and has first derivative bounded by $C|q|$ there. The factor $\pi_+ P_M(q)$ vanishes to first order there. All higher derivatives up to any fixed order are uniformly bounded.

For a nonprincipal alias the diagonal-block resolvent is
$$
 \frac{
 \begin{pmatrix}
 \mathrm i\tau & L\pi_+P_M(q)\\
 LP_M(q)\pi_+^\dagger & \mathrm i\tau P_M(q)
 \end{pmatrix}}
 {L^2/(1+v_M(q)\cdot v_M(q))+\tau^2}
 \ +\ \frac{1}{1-\mathrm i\tau}
                  \begin{pmatrix}0&0\\0&1-P_M(q)\end{pmatrix}.       \tag{5}
$$
The denominator in (5) is interpreted by the analytic scalar in bands (5), including at a graph pole. For $q=(p+2\pi l)/L$ with $|\operatorname{Im}p|\le c$, a sufficiently small $c$ gives modulus at least
$c'((L|\operatorname{Re}q|)^2+\tau^2)$ whenever $L|\operatorname{Re}q|\ge1$ or $|\tau|\ge1$. Indeed the change in the denominator under the shift is at most $C(cL|\operatorname{Re}q|+c^2)$. Use this estimate also on the real neighborhoods used for finite differences.

Here is the absolute Fourier summation in detail. Use centered representatives of the fine torus with periodic boundaries. Partition it at the scale $b/L$ with $b=\max(1,|\tau|)$. For $b\le L$ take a smooth ball of radius $2b/L$ and dyadic annuli outside at radii $s/L$, $s=2^k b$ up to a fixed multiple of $L$. Use a smooth fixed radial function equal to one on the unit ball and zero outside the double ball, its consecutive dilates subtracted, and a final complementary cutoff on the torus. The derivatives of order $m$ are bounded by $C_m(L/s)^m$. If $|\tau|<1$ suppress a ball $L|\operatorname{Re}q|\le1$ by a smooth cutoff equal to one again for $L|\operatorname{Re}q|\ge2$. No nonprincipal alias is removed, since it has $L|\operatorname{Re}q|\ge\pi$. A possible principal contribution will be deleted separately. For $b>L$ take the whole torus with $s=L$.

For the first summand of (5), on a localized annulus use the size bound $C/s$, and on the ball use $C/b$. The order-$m$ derivative in a real $q$ coordinate has the same bound times $C_m(L/s)^m$ with $s=b$ on the ball and $s=L$ when $b>L$. To see this, measure derivatives in units $s/L$. On an annulus the numerator and its first six such derivatives cost at most $C s$ and the denominator and its derivatives cost at most $Cs^2$. On the ball use $b$ instead of $s$. The bounds for the inverse denominator follow by differentiating its product with the denominator. For $b>L$ the numerator costs $Cb$, the inverse denominator $C/b^2$ and their derivatives have these bounds at unit scale. The second summand of (5) has a fixed smooth symbol bound $C/b$ with the same bounds for all six derivatives, so it needs just the full torus.

Conjugation by the cell Fourier transform makes the entry from offset $r'$ to $r$ an alias sum with factor $L^{-4}e^{\mathrm i q\cdot(r-r')}$. The factor involving only $p$ is bounded uniformly and taken out of the alias sum. Denote the size bound of one piece by $D$. There are at most $Cs^4$ sampled aliases in it. A sixth forward difference of the samples in any one axis has size at most $CDs^{-6}$ by the integral formula for finite differences, and has support of at most $Cs^4$ points. The shift is periodic on alias labels. For $d$ the largest periodic offset distance, multiplication by the sixth power of the Fourier difference on that axis costs at least $(4d/L)^6$ for $0<d\le L/2$. The undifferenced estimate covers $d=0$. Together these give
$$
 \left|(\text{piece})^r{}_{r'}\right|
       \le CD (s/L)^4 (1+s d/L)^{-6},\qquad
 \sum_{\substack{r'\\\mathrm{cell\ offsets}}}
 \left|(\text{piece})^r{}_{r'}\right|
       \le C'D .
$$
For example, the last sum counts at most $C(1+d)^3$ sites at distance $d$ and uses $s\le C L$. The reverse bound is identical. The ball and the geometric sum over annuli cost $C/b$. Removing the principal alias from the smoothed expression subtracts a single mode bounded entrywise by $C L^{-4}/b$. These arguments are pointwise at each complex $p$ in the fixed strip. The auxiliary cutoffs need no holomorphic continuation.

### 4.2. Restoring the omitted modes and the coarse block

Keep the principal alias and the coarse slots as the finite block. All remaining fine aliases constitute the high block with inverse (5). Its coupling to the finite block has at alias $l$ the factor $\sqrt L\,t_l$ or its reflected partner. In the fine source the coupling has range in $P_M$, and on the target it lies in plus spin. Thus the last summand of (5) is killed on the coupled side. The product of the high inverse with the coupling, in either order with compatible orientation, has alias bound
$$
        \frac{C}{1+|l|+|\tau|}
                \prod_{\substack{\mu\\\mathrm{axes}}}(1+|l_\mu|)^{-j}.
$$
Its absolute sum is bounded even for $j=1$. The shell $2^k\le |l|_\infty<2^{k+1}$ costs at most $C2^{-k}(1+k)^4$. Hence its position entry at each fine offset costs $CL^{-2}$, including the inverse transform factor. Inclusion and extraction of the principal alias satisfy the same estimate.

To verify the block inversion, write the matrix in high and finite order as
$\left(\begin{smallmatrix}D&B\\ C&E\end{smallmatrix}\right)$ in this calculation only. Its inverse is
$$
 \begin{pmatrix}D^{-1}&0\\0&0\end{pmatrix}+
 \binom{-D^{-1}B}{1}
 (E-CD^{-1}B)^{-1}
 \begin{pmatrix}-CD^{-1}&1\end{pmatrix}.
$$
The middle inverse is the finite corner of (4), so its norm is bounded by $C'/(1+|\tau|)$. After transforming the outer factors back, the added fine–fine, fine–coarse, coarse–fine and coarse–coarse entries cost respectively
$$
       \frac{C}{1+|\tau|}\,(L^{-4},\,L^{-2},\,L^{-2},\,1).
$$
Summing the $L^4$ offsets with the two end weights of §2 proves the asserted $C/(1+|\tau|)$ bound in a cell. The same calculation covers $L=1$ with the high block empty.

### 4.3. Passing to the cover

The complete inverse in the offset basis is analytic and periodic in $p$. Alias permutations and offset phases cancel at opposite faces. For a fixed cell displacement $y$, shift the four contours by a common small amount in the signs that yield decay. The sum of absolute coefficients over all opposite offsets is bounded by the integral of the corresponding absolute sum on this **one** contour. Both weighted sums at that displacement are at most
$$
                   C e^{-c|y|_1}/(1+|\tau|).
$$
The actual fine length is bounded by $CL(1+|y|_1)$. Summing gives the two assertions before §4.1, with the rate chosen to retain at least half the exponential for moments and the grouped reads. In particular these estimates are uniform on a torus with arbitrary compatible flat holonomy, since every lift is retained separately.

## 5. The true curved matrix and its resolvents

The fine projection differs from the canonical lift of its free symbol by at most $C\delta$ in both sums at a fixed fine rate. For $M>1$, use the free involution of bands §3. Its square after transport differs from one by at most $C\delta$ by the ordered comparison in §2, with the within-path permutations charged at their squared lengths. The fixed-strip estimates of bands §2 pay these moments. For the actual projection use half of one plus the transported involution times the binomial series of its squared inverse square root. The absolute sum of the terms beyond the constant is at most $(1-C\delta)^{-1/2}-1$. For $M=1$ take the free Wilson resolvent on a fixed contour segregating the positive band. The free Wilson gap and the uniformly bounded first derivatives give its fixed strip. The Wilson hops are the actual signed hops. Their product with the lifted resolvent has error at most $C\delta$ by §2, also on the intervening real gap. Correct by a geometric series and integrate on the contour. This gives the same bound for the positive projection and the persistent gap. These arguments use single-lattice displacements before grouping the fine sites into cells.

On the coarse lattice the plaquette defect is at most $4\varepsilon+L^2\delta$. Indeed replace the four coarse transporters in order and move each of $L$ fine steps past the $L$ steps on the other axis. The previous single-lattice argument therefore costs $C(\varepsilon+L^2\delta)$ for $H$. In a remaining canonical coarse coefficient replace each coarse step by its actual straight fine path. The summed cost is bounded by $C\varepsilon$ using one coarse displacement moment. These replacements read both transporters and have connected fine length at most a fixed multiple of the original coarse length times $L$. Thus
$$
   \|P-\mathcal V(P_0)\|_a\le C\delta,\qquad
   \|H-\mathcal V(H_0)\|_a\le C(\varepsilon+L^2\delta).              \tag{6}
$$

The single measured average has original fine entries bounded by $CL^{-5/2}$. The fourfold convolution of probability boxes has maximum at most $L^{-4}$ before multiplication by $L^{3/2}$. Both supports have at most $CL^4$ offsets and bounded multiplicity at a fine point when the coarse origin varies, counting the lifted cells. Every generating path has at most $8L$ steps. Consequently $S,S^\dagger$ cost $CL^{-1/2}$ in §2 and at most $C\sqrt L$ with a first fine moment. Sorting the actual paths into canonical order costs at most $C\delta L^2$ per unit scalar weight. Including the optional scalar factor gives an error at most $CL^{-1/2}(\varepsilon+L^2\delta)$ in the two weighted sums. All these bounds use the original paths before any cancellations except the explicitly grouped route differences.

The four free blocks of $\widehat A$ in fine, coarse order have sizes bounded by
$$
 C\begin{pmatrix} L&1\\1&1\end{pmatrix}.
$$
Each has first moment at most $CL$. For the fine–fine block this uses the fixed fine rate of $P_M$ before the multiplier $L$. For the others use the preceding bounds, the coarse first moment $CL$, and the sum of lengths under composition. The same bounds hold for the free doubled matrix with its diagonal projection. In forming the physical blocks there are just the following errors.

* The fine–fine block costs $CL(\delta+\|B-1\|_a)$.
* In the mixed blocks the comparison of the factors costs $C(\varepsilon+L^2\delta+\|B-1\|_a)$. For the product of the undressed lifts use §2. The first moment of the column after multiplication by $\sqrt L$ is at most $CL$, the other first moment at most $CL$.
* The coarse–coarse block and the diagonal complementary projection use (6).

The lower left block requires the actual adjoint. In comparing with its free lift, take the reversed products in the preceding factor calculation, including the reversed individual column paths. This pays for the change of canonical order even when the two transports differ. We obtain in both weighted sums
$$
 \mathcal D-\mathcal V(\mathcal D_0)
 \quad\text{bounded by}\quad
                 C(L^2\delta+\varepsilon+L\|B-1\|_a).                \tag{7}
$$

For the product with the free resolvent, the term $-\mathrm i\tau$ is a zero-step scalar. Its product error vanishes identically. Multiplying (7) by the direct resolvent and using the two first moments from §4 and this section gives
$$
 1-(\mathcal D-\mathrm i\tau)
              \mathcal V\big((\mathcal D_0-\mathrm i\tau)^{-1}\big)
 \quad\text{bounded by}\quad
 \frac{C(L^2\delta+\varepsilon+L\|B-1\|_a)}{1+|\tau|}.              \tag{8}
$$
Choose $c_1$ so the right side is at most $1/2$. Sum the powers of exactly this grouped defect on the right of the direct resolvent. In the finite square space the resulting right inverse is the two-sided inverse. Thus the true resolvent has both sums bounded by $C/(1+|\tau|)$ and its difference from the direct lift by
$$
          \frac{C(L^2\delta+\varepsilon+L\|B-1\|_a)}
                        {(1+|\tau|)^2}.                             \tag{9}
$$
Only the free moments in the product comparison require the extra exponential reserve. The graph terms in (7) are ordinary concatenations and are charged at their original rate $a$.

## 6. Restoring the physical matrix entries

Set $\tau=0$. By §3 the original inverse has the block bounds
$$
 \begin{pmatrix}
     K|_{F_+} & K|_{G_-}\\
     T|_{F_+} & T|_{G_-}
 \end{pmatrix}
 \quad\text{bounded blockwise by}\quad
 C \begin{pmatrix}L&\sqrt L\\ \sqrt L&1\end{pmatrix}.               \tag{10}
$$
The same bounds times $L^2\delta+\varepsilon+L\|B-1\|_a$ hold for the difference from the free lifts by (9). This proves the operator bound. Since $A_F$ has fine and coarse target rows bounded by $C$ and $C/\sqrt L$, the internal projection $BKA_F$ costs $CL$ in the ordinary fine sums. The rows of $A_G$ cost $C/\sqrt L$ and $C$. Thus $TA_F$ and $BKA_G$ each cost $C\sqrt L$ in the two weighted sums. From the left inverse identity,
$$
        K A_G(1-H)=0,\qquad T A_G(1-H)=1-H .
$$
Consequently $BKA_G$ equals $E_h$ and $Y=1-H-TA_G$. Reversing the weights on the two ends gives exactly $L^{-2}C\sqrt L$ at the fine root and $L^2 C\sqrt L$ at the coarse root.

For $TA_G$ replace both factors by their direct lifts. By (9), (10) and the column estimate this costs $C(L^2\delta+\varepsilon+L\|B-1\|_a)$. The first moments of the two free blocks of $T$ cost $CL^{3/2}$ and $CL$ by §4. Those of $A_G$ cost $C\sqrt L$ and zero. The remaining product comparison costs at most $C\delta L^2$. The free product is $1-H_0$ by [ends (5)](../../overlap_occupied_ends_dec24.md). Linearity of the lift and (6) prove (2). No positivity of a massless finite-volume vacuum pairing was used.

## 7. The scalar and derivatives

For the quaternionic data, invertibility and the paired orientations of rectangular (4) give $\lambda>0$. On the actual full source the second diagonal factor in (3) acts by $\sqrt L$ on precisely $\operatorname{ran}P$ and by one on $\ker H$. On the target the first one acts by $\sqrt L$ on $F_+$. Each singular value of the restricted $\widehat A$ occurs twice in $|\mathcal D|$. All extra eigenvalues there are one. Hence
$$
 \boxed{\displaystyle
 \log\lambda
   =\tfrac12\operatorname{Tr}\log|\mathcal D|
     -\tfrac{\log L}{2}
        \big(\dim_{\mathbb C}F_++\operatorname{Tr}P\big).}           \tag{11}
$$
In particular the rank term cannot be dropped. It is a local trace by §5. For the first term use the exact identity
$$
 \log|\mathcal D|
   =\int_0^\infty
     \left[\frac{\tau}{1+\tau^2}\,1
          -\frac{(\mathcal D-\mathrm i\tau)^{-1}
                      -(\mathcal D+\mathrm i\tau)^{-1}}{2\mathrm i}
     \right]d\tau .
$$
On a nonzero real eigenvalue $x$ the primitive is
$\tfrac12\log((1+\tau^2)/(x^2+\tau^2))$. Up to $C_2L$ the two weighted sums are bounded after integration by $C(1+\log L)$ by (8)–(9). Above $C_2L$, take $C_2$ greater than twice the coefficient of $L$ in the bound for $\mathcal D$. The common identity term cancels. The integrand equals
$$
       \tau^{-1}\big((1+\tau^{-2})^{-1}1-
                                (1+\tau^{-2}\mathcal D^2)^{-1}\big)
$$
and has absolute sums at most $C L^2/\tau^3$ by the geometric series. This tail costs an absolute constant.

For each term the resolvent parameter is integrated with its fixed list of read paths, before summing over the lists. The bounds just proved justify this order by absolute convergence. Taking diagonal entries removes the end weights. Each read union is connected to its root. The expansion is gauge invariant after tracing the fixed spin and color blocks for covariant data. Equation (11) gives the original total scalar. A prescribed decomposition using the individual diagonals of $\tfrac12\log(AA^\dagger)$ need not coincide termwise with (11).

For a fixed derivative order $k$, the differentiated transport sums are bounded at smaller rates by the exponential reserve times a polynomial in length. In a product of $m$ defects in (8), at most $k$ lose their undifferentiated bound $1/2$. The sum at $m\ge k$ is bounded by $C_{k,L}(1+m)^k 2^{k-m}$ using the assumed differentiated input bounds. For the infinite tail of the scalar integral start the differentiated geometric sum at the first nonconstant term and retain its $\tau^{-3}$ integrable factor. For a fixed site hit by a term of length between $j$ and $j+1$, there are at most $C(1+j)^4$ possible roots, also on a small period. Spending an additional positive rate sums these contributions. No smooth continuation of a hard event indicator is required.

The bounds are for one transfer. They leave the probability and physical source cost of the complementary chart, the simultaneous stationary and forced histories and the all-scale signed normalization to be proved.
