# Refining the layers at fixed bare data

This note estimates the pressure error in replacing the continuous heat evolution by [the finite stack](layers.md). The constants do not grow with the four-dimensional periods or the layer counts. In particular the layer and volume limits commute for the pressure. The argument does not require positivity of the interacting Pfaffian at given links and scalar data.

## 1. Result

For each real color block $a$ take steps of total $u_a/2$ with $0\le u_a\le u_{\max}<\infty$ and let $\epsilon=\max r_{a,j}$. Use fixed local data as in [Stack positivity](layers_positive.md). Require the lower bound there on $z_{\rm lay}$ to be uniform. This holds for $\mathcal M(0)=0$ with the potential finite and continuous near zero. Indeed $p(3)\ge1$ and the entries of $R_0$ lie in $[0,1]$, so one can use a common scalar neighborhood of zero. It holds as well for (5) of [One-step positivity](layers_transfer.md) with a finite continuous potential. Let $p_{\boldsymbol r}$ and $p_u$ denote $\mathcal V^{-1}\log Z$ for the finite stack and the heat model at these total lengths. Put
$$
             b_2(\boldsymbol r)
                 =\frac1{2\mathcal V}\sum_{a,j}r_{a,j}^2
                                                \operatorname{Tr}H_a^2 .
$$
This is a **constant**. In fact $\operatorname{Tr}H_a^2=13N_a$ where $N_a$ counts all spin-color-site coordinates on the block. Use the sum of squared Hilbert–Schmidt norms of the Wilson entries. The diagonal contributes 9 per coordinate. The eight projectors have half rank. On an axis of length two the two hops between a given ordered pair of sites are orthogonal in the spin trace, so the same 4 remains.

**Theorem.** There are positive constants $C,\epsilon_0$ depending only on the fixed data and uniform bounds above such that for $\epsilon\le\epsilon_0$ and every even box,
$$
      |p_{\boldsymbol r}+b_2(\boldsymbol r)-p_u|
                  \le C\sum_{a,j} r_{a,j}^3 .                       \tag{1}
$$
The same holds for the thermodynamic pressures. For $m$ equal steps on each block, $p_{\boldsymbol r}=p_u-b_2+O(m^{-2})$ with
$b_2=\sum_a 13N_a u_a^2/(8m\mathcal V)$. The uncorrected error is generally first order. Multiplication by $e^{\mathcal V b_2}$ does not change any normalized field expectation.

## 2. The ordered expression

In the finite Fock space of [Heat action (5)](heat_action.md) write $\mathfrak W$ for the linear map taking a monomial in exterior letters $(\bar w,w)$ to the full antisymmetrization of the same ordered list of $(a^\dagger,a)$, with division by the factorial. In particular
$$
     \mathfrak W(\bar w_i w_j)=a_i^\dagger a_j-\delta_{ij}/2.
$$
Contractions in these variables are made at one specified layer at a time. For a real step $r$ the one-layer operator is
$$
  U_r=\mathfrak W(e^{2r\bar w^T H w})
      =\prod_{\ell}\big((1-r h_\ell)(1-n_\ell)
                                  +(1+r h_\ell)n_\ell\big) ,         \tag{2}
$$
with $n_\ell$ the fermion occupation in a Wilson eigenbasis. The product counts complex coordinates here. To check (2), change the creation and removal bases contragrediently and use antisymmetrization on mutually orthogonal modes. The expression has no singularity at $rh_\ell=\pm1$.

In (5) of Heat action replace the heat evolution by the ordered product of $U_{r_j}$ from left to right in increasing $j$. On the unnormalized pair state the two coefficients of a quaternionic pair become $q(h)^2,p(h)^2$. The same separately affine polynomial proof gives exactly the boundary integral of Layers (4), with (6) of Heat action for independent $\eta,\chi$. This proves the claim for arbitrary boundary tests.

We also need insertions **inside** a layer. For these use $w_j,\bar w_j$ of Layers (1), placing such letters inside the same antisymmetrization as the exponent of that layer. Use the external permutation to collect the boundary factors first and then the layers in order. Here is a verification including the contact convention. At zero generator the normalized extended Gaussian in row order $\eta,\chi,(\bar w_j,w_j)_{j=1}^m$ has two-point matrix $G$ with blocks
$$
 \begin{gathered}
  G_{00}=\operatorname{diag}(2C,-C),\qquad
  G_{0j}=\begin{pmatrix}-i\Gamma&-iC\\0&0\end{pmatrix},\\
  T=\begin{pmatrix}P_+J&P_+\\P_-&-P_-J\end{pmatrix},\qquad
  G_{jk}=\begin{cases}T&j<k,\\ (T-T^T)/2&j=k,\\ -T^T&j>k.\end{cases}
 \end{gathered}                                                      \tag{3}
$$
In (3) $P_\pm$ are chiral. To verify directly set $d_j=(-1)^{j-1}$ and use $b_1=\sum_j d_j w_j$ and its bar. In the $w$ coordinates the exponent matrix at zero generator has boundary blocks $C/2,-C$, off-diagonal $\eta$-to-layer row $-i d_j[\,I,J\,]$, no $\chi$ mixing and layer blocks
$$
            2d_jd_k\begin{pmatrix}
               J&-\operatorname{sgn}(k-j)I\\
               -\operatorname{sgn}(k-j)I&-J
            \end{pmatrix}.
$$
Indeed replacing each $w_j$ by $b_j+b_{j+1}$ takes the mixed entries to $2$ above and $-2$ below the main diagonal, with all others zero. Multiplication by (3) gives minus the identity. Equivalently in this multiplication one uses
$\sum_k d_k=(1-(-1)^m)/2$ and
$\sum_k\operatorname{sgn}(k-j)d_k=\sum_k d_k-1$.
Normalization of the empty reference is one by Layers (4).

In the ordered Fock expression at zero generator the two-point functions of creation and removal letters between the filled bra and the onsite pair ket are $T$. Antisymmetrizing in one layer gives the middle value of (3). At the boundary $L\mapsto iX$ gives covariance $C$ and mixed row $[-i\Gamma,-iC]$. The independent contact (6) of Heat action adds covariance $-C$ to the $\chi,\chi$ and $L,\chi$ entries with no mixed layer entry, giving the indicated blocks in $\eta=L-\chi,\chi$. These two-point tests determine the ordered moments by the fermionic Wick rule. For example moving the even pair exponential producing the ket from the filled state to the far left conjugates each linear letter to a linear letter and leaves the filled bra unchanged. Wick expansion in the filled state then applies. Within one layer antisymmetrization replaces each internal contraction by its antisymmetric part, since contractions to earlier and later lists retain their order. The independent Gaussian contact is also a pair rule. Thus the entire zero-generator exterior functional agrees with (3). Multiplication by each layer's exterior exponential proves the asserted insertion formula at arbitrary generator. In particular a **zero step** allows a marked operator at a specified gap, with the half-delta correction in (2).

## 3. A uniform bound

At bounded total length the absolute upper bound in Stack positivity (2) can be chosen independently of all the counts. One can use $\|U_r\|\le e^{r\operatorname{Tr}|H|}$ from (2), or the following estimate also for marked steps. Expand the exponential on the left of (2) in spin-coordinate entries. The sum of the absolute coefficients before collecting like terms is bounded by
$$
                    \exp(2r\sum_{ij}|H_{ij}|)\le e^{C r\mathcal V}.
$$
A product of fixed coordinate letters inserted at that layer costs at most one in this estimate since each antisymmetrized product has operator norm at most one. The same applies for additional ordered insertions at zero steps. The total cost over all steps is $e^{C'\mathcal V}$. On the boundary use the finite onsite polynomial estimates of [Heat positivity](heat_positive.md). The same bounds hold after reflection of the local letters, since each resulting change of frame on a site costs only a fixed constant per original letter. A site may have a fixed number of specified such letters at arbitrary layer positions.

Use now the incident charges of [Sparse measurements](heat_sparse.md) with the full exterior reflection of Stack positivity. A fixed number of letters per marked site, including $w,\bar w$ and boundary fields, has the uniform extensive estimate on every doubled configuration just proved. The copies retain the original maximum multiplicity at a site. In this step the marked $w$ letters at a site are held together, so a reflection in a physical axis never increases the number of layers they occupy at a site. It follows that there is $A_*>1$, independent of periods and refinement, such that a product with boundedly many marked sites and an arbitrary bounded function of $k$ measured links costs at most
$$
                         C_{\rm marks} A_*^{2k}\|F\|_\infty          \tag{4}
$$
in absolute **normalized** value. To make $A_*$ independent of the number of fixed marks in a later estimate, one can divide the site factors by their scalar moment bounds and the sums of the absolute coefficients of the marked operators in any reflected frame before applying the extensive bound. These costs are then restored in $C_{\rm marks}$. For (1) it suffices to use the same fixed family of types with at most two spin letters.

## 4. Vary the steps at fixed total length

For $11r<1$, the product (2) also reads
$$
       U_r =\det(1-rH)\exp\big[d\Gamma(2\operatorname{artanh}(rH))\big].
$$
All operators for a block commute. Along a variation of all steps insert in one gap the logarithmic derivative of their product. This does not take a logarithm of a Fock **matrix element**. The trace of every odd function of $H$ need not vanish. Use the centered second quantization
$$
       L(B)=d\Gamma(B)-\operatorname{Tr}B/2 .
$$
For the derivative of the product multiplied by the constant correction $e^{\mathcal V b_2}$ one obtains the insertion
$$
 \sum_{a,j}\dot r_{a,j}
    \left[
        -\operatorname{Tr}\!\left(\frac{r_{a,j}^3 H_a^4}
                                            {1-r_{a,j}^2 H_a^2}\right)
        + 2 L\!\left(\frac{H_a}{1-r_{a,j}^2 H_a^2}\right)
    \right].                                                       \tag{5}
$$
Indeed the uncentered determinant derivative is $-\operatorname{Tr}H/(1-rH)$ with the trace of the quotient intended. Centering adds $\operatorname{Tr}[H/(1-r^2H^2)]$, leaving $-\operatorname{Tr}[rH^2/(1-r^2H^2)]$. The correction cancels its leading term. The leading $2L(H_a)$ cancels in the sum if each total length is fixed.

Each trace or marked $L(H^k)$ in the geometric expansions of (5), integrated with the original numerator and divided by the empty denominator, has absolute value at most
$$
                          C \mathcal V(11 A_*^2)^k .                \tag{6}
$$
For the trace root the path at each possible site. For $L$ use one marked zero step with the two end letters, using precisely the centered convention of section 2. Sum over all paths from the root. The sum of the spin coefficient bounds costs $11^k$, by the diagonal and directed projectors. The remaining color product is unitary with at most $k$ measured links, so (4) applies before summing the roots. This proves (6) even for winding. The argument bounds the expectation of the whole insertion after normalization. In particular it never infers a relative error by dividing an absolute numerator error by an exponentially small empty integral.

Choose $\epsilon_0$ with $11 A_*^2\epsilon_0<1/2$. The convergent series and the cancellations in (5) give
$$
  \left|\tfrac{d}{dt}(p_{\boldsymbol r}+b_2)\right|
                         \le C\sum_{a,j} |\dot r_{a,j}|\, r_{a,j}^2 .
$$
Compare two lists of the same total lengths by padding with zero steps and interpolating linearly. The bound integrates to at most a fixed constant times the sum of cubes over **both** lists. At fixed periods let the second list tend to the continuous-heat limit. Its sum of cubes tends to zero, and the finite integral converges by (4) of Layers. Strict positivity gives the logarithm limit. This proves (1). The pressure bounds and monotonicity in each even side permit taking the thermodynamic limits with exactly the same error. In particular the corrected pressure converges jointly for any approach to infinite volume and zero mesh.

The argument estimates a scalar observable. The fixed-box convergence of each marked moment does not, without more work, show uniqueness of the infinite-volume local state as the layers are refined. [The checks](check_layers_refinement.py) compare the ordered Gaussian, the centered step derivative and the pressure correction.
