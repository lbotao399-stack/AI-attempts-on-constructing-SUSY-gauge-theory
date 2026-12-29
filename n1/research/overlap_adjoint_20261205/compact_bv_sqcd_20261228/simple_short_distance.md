# Short distances and a test for nonzero fields at every simple color

We pass from [positive products](simple_positive.md) to a nondegeneracy estimate for renormalized fields. The smearing length is now a fixed physical level during the removal of the cutoff, then tends to zero. This is a different limit from [the microscopic words](simple_letters.md). Among its uses is the lower bound in the remaining one-dimensional charge channel of [Current](simple_current.md).

## 1. Result and comparison fields

Use all hypotheses and estimates of [Columns](simple_columns.md), Positive products and Microscopic words, including the input revisions, choice of plateaus, vacuum division and subsequences. We invoke the following proof estimates, at the revision of Start.

* [Short distance, sections 1–7](../overlap_schedule_short_distance_dec26.md), denoted by Short here, with **all five** corrections of [the supplement](../overlap_schedule_short_distance_review_supplement_dec26.md). The reference to its section 7 below only concerns the free spin calculations. In particular there is no input lower bound on an interacting correlation.
* [The free kernels](../overlap_short_distance_dec25.md), [gauge window](../overlap_window_gauge_dec25.md), [Gaussian disintegration](../overlap_window_step_dec25.md) and the [free equations calculation](../overlap_schedule_field_equations_dec26.md), section 1.

We give the transfer argument, specifying the field coordinates, the changes needed in these proofs and the resulting finite lower test. All results for the interacting functional are conditional on the indicated analytic inputs.

Take a parity and a finite upper weight $w_*$, using the weight spaces from Columns. For the moment retain all vectors of
$$
        \mathcal V=\bigoplus_{w+|\gamma|\le w_*} V_w
$$
with their own columns, including total derivative vectors. $V=(v_{w,\gamma})$ uses $\partial^\gamma f$ for its test on $v_{w,\gamma}$. Keep the scalar prescription of Positive products. Take a single reference level $r$ for this list, transporting any lower reference using the ordered inverses of Columns. Pass to further simultaneous subsequences as needed for the finite matrices at each fixed scale. There are only countably many weights and levels, and smooth profiles are handled by the same bounds and separability as in Positive products.

We use the **reading metric** $(\, ,\,)_0=-\operatorname{tr}_L/l$ of [Start](simple_start.md). The free law has independent colors $a=1,\ldots,d$ and a Maxwell curvature $F=dA$ and a Majorana $X$ in each. In source order its kernels in momentum space are
$$
 \langle A^a_\mu A^b_\nu\rangle_0(p)=
              \frac{\delta_{ab}\delta_{\mu\nu}}{|p|^2},\qquad
 \langle X^a X^b\rangle_0(p)=
              \delta_{ab}\frac{-2i\gamma\cdot p}{|p|^2}C^{-1}.       \tag{1}
$$
Only the curl of the first kernel is used. In a slot basis that already includes the spin pair rotation use the graph in place of the second formula as in [Phase (1)](../overlap_current_phase_dec25.md). Field order costs $i$ per raw slot. If instead the connection components are in the physical metric $-2\operatorname{tr}_L$, the numerator of the first covariance is $2l\,\delta_{ab}\delta_{\mu\nu}$. The factor four of the defining $SU(2)$ formula is this $2l$. There is no second such factor on the canonically oriented spin coordinates. Write $\Phi(V;f)$ for the sum of the free smeared Wick polynomials in (1) on the indicated profile derivatives. Inside each polynomial use the independent linear jet coordinates of [Jets](jets.md).

Put $u_q=1+\log\log x_q$, $K_q=\lceil u_q^5\rceil$, $P_q=e^{u_q^3}$, $\epsilon_q=e^{-u_q^4}$. Use interior levels $q$ with the index and slot weight constant for $|s-q|\le4K_q$. For the bump $f$ put $f^{(q)}(x)=f((x-z_q)/a_q)$. Write $O$ for the interacting renormalized fields. There are invertible changes $I_q$ into the fixed coordinates, of the form
$$
  O(I_qV;f)=O^{[q]}(E_q V;f),\qquad
  O^{[q]}(U;f)=a_r^{-4} O(\mathcal L_{q,r}^{-1}U;f),\qquad
  \|E_q\|+\|E_q^{-1}\|\le P_q^C .                                   \tag{2}
$$
Here the upper endpoint uses $a_q^{|\gamma|}\partial^\gamma f$ in the readings, so the matrices $\mathcal L$ include the change from $\rho_q$ to $a_q$. This only costs a power of $b_q$ at this endpoint. There is no $P_q^C$ bound claimed for $\mathcal L_{q,r}$ or $I_q$.

**Conditional short-distance estimate.** For any fixed list, for smooth bumps in a fixed compact ball with mutual distances at least $2\delta>0$, and all sufficiently large interior levels,
$$
 \left|\omega_\infty\left(\prod_i O(I_q V_i; f_i^{(q)})\right)
                  -\left\langle\prod_i\Phi(V_i;f_i)\right\rangle_0\right|
 \le C\epsilon_q\prod_i\|V_i\|\|f_i\|_{C^R}.                        \tag{3}
$$
Use the seminorm order of Positive products (1) plus $\lceil w_*\rceil$ on these compact sets. The bound is independent of $z_q$. In even weight below six and odd weight below $13/2$, $E_q$ is the diagonal
$$
                  (t_q\sqrt{\beta_q})^n h_q^k                       \tag{4}
$$
to error $O(\epsilon_q^2)$ on $n$ curvatures and $k$ slots. At larger weights there are finite mixings specified below. All identifications commute with color automorphisms, the signed coordinate symmetries and reflection with the chosen source convention.

## 2. The interacting estimate before the Gaussian evaluation

Here and below choose the constants and delays as in Short for the fixed color data, including the marked proofs of Columns. For example the scale-polynomial bounds use
$$
       x_s=x_q+B_g\log M_{q,s},\qquad
       P_s\le P_q M_{q,s}^{\eta}\quad(s\ge q)
$$
for every $\eta>0$ after delay. The latter follows by differentiation of $(1+\log\log x)^3$ and $B_g>0$ fixed. Pre-ratio constants through the required orders may be taken $\le L(j)^{1/600}$. None of the comparison steps changes the massless density being fitted.

With $O^{[q]}$ as in (2), let $A_s(I)$ be its connected arrays on the shrunk profiles. The actual supports are disjoint so there are no mixed Taylor counterterms. Denote by $w_I$ the sum over levels of the extracted connected scalars for $|I|\ge2$. Use the singleton subtraction also in the representation by these arrays. The following are the estimates of Short (10)–(15) needed for the comparison.

1. For $s\ge q$ the singleton per-root norms grow by at most $P_q^C M_{q,s}^{c_*}$ for a fixed $c_*$ by the ordered lift in Columns. Their total norms have at most a further factor $P_q^C M_{q,s}^4$. A mixed set requires a cover of size at least $c_\delta M_{q,s}^{19/20}/b_q$ by the separation and $b_s\le C b_q M_{q,s}^{1/20}$. The fixed marked growth and spare cover of Columns section 5 thus give $e^{-c'_\delta M_{q,s}^{19/20}/b_q}$ at $s\ge q+K_0$ for $K_0\le C u_q$, by absorbing the fixed powers of $M_{q,s},P_q$ in the spare exponent. The remaining $K_0$ steps cost at most $P_q^C$. Below $q$ use total norms with no child factor, as in Microscopic words (6). The lowest nonconstant weight is three for **every** simple algebra. Thus $|A_s(I)|_1+|w_s(I)|_1\le P_q^C M_{s,q}^{-29/10}$ there, with singleton subtractions understood. In particular $|w_I|\le P_q^C$.
2. The smallness of remaining arrays at one root does not alone control the limit when the period grows. Apply the reflected-cell estimate of [Positive products section 4](simple_positive.md#4-compactness-and-bounds-independent-of-the-period) to a word with these within-cell scalar cumulants removed. In coefficient order use $\sigma(I)w_I$ in its exponent if $w_I$ is in field order, with $\sigma(I)=(-1)^{b_I(b_I-1)/2}$ on $b_I$ odd labels. This is the sign conversion in the supplement. The cells have fixed physical size and the bump center has a fixed margin from faces by choice of shift. Mark $m$ touched cells below $q$ with factor $M_{\max(s,l_0),q}^{14m/5}$ and each label with $r_0=P_q^{-C}$, using the weights of Short (12) above $q$. The single-cell total estimate leaves $M_{s,q}^{-1/10}$. Each set touching $m\ge2$ cells pays $e^{-c(m-1) M_{0,s}^{19/20}}$ at $s\ge l_0$, sufficient for the ratios of these weights and the step powers for a fixed $l_0$ independent of $q$. This is precisely the recursion (14) of Short with the color-dependent constants fixed in advance. The scalars touching one cell cancel by reflection covariance, including order reversal. The divided filled bound and the positive-half Cauchy–Schwarz argument therefore cost $P_q^C M_{0,q}^{-14/5}$ per required cell. The vacuum bound used is [Vacuum (4)](simple_vacuum.md) on this very schedule.
3. Hence in the limit the full moments differ from the graded partition sums in the $w_I$ by at most $P_q^C M_{0,q}^{-14/5}$. One can take subsequences of these scalars at fixed $q$ first, using the stated finite seminorm estimates. Odd scalar blocks vanish. Across even blocks the source sign conversion factors multiply, yielding exactly the permutation sign for the original odd fields.

The same proof applies to the enlarged coordinate space with repeated derivative labels. It uses only the existence of the full inverse matrices and of the fixed-dimensional columns. Neither the field equations nor a comparison to any earlier field family has been used.

## 3. Reading coordinates at the top of a short window

Use $t=q+2K_q$, and $L=L(J_q)$ in the window. Start a comparison mark at $t$ on the actual density, with the **regular projected** letters of Short (7), and replace the clover divided by $t_t$ by $\sqrt{\beta_q}$ times the clover. Use the reading metric, or multiply each curvature by the fixed conversion of section 1. Omit the slot weights. Wick order by subtracting all internal pairs of the linearized stencil at $t$ with the free *projected* state, with the Koszul signs, leaving out constants. A difference operator is applied also in evaluating its contraction. Multiply by $M_{q,t}^{w-4}$ for one vector $v$ of weight $w$ and use the sampled profile $f^{(q)}$. On the cover the curl covariance at $s$ is
$$
       d_1(d_1^* H_s d_1+d_0d_0^*)^{-1}d_1^* ,
$$
with the stationary curvature metric and color identity. The fermion state uses the graph **minus the projection** as in (9) of Microscopic words. Using raw contractions at $t$ for this comparison with projected inputs would leave an unwanted lower field.

Let $A_q$ be the actual array obtained on transporting this mark to $q$. Define $e_q(v)$ by matching the readings through order $w$,
$$
                  (\mathcal P\mathcal D_q)e_q(v)=\mathcal P A_q,    \tag{5}
$$
with the columns starting at $t$ and including the profile monomials. Extend by shifts of the profile derivative to $E_q$. These are common coordinates by the root covariance of Columns. The estimates comparing different starts there include the use of an intermediate mark on the same history in (5).

Here are the changes in the proof of Short (16)–(28).

* In a color-orthonormal basis the linear gauge step is the stationary scalar step in each component. The conditional Gaussian curvature fluctuation must be kept, by the disintegration in the gauge window. The sum of that covariance and the covariance of the open images is the incoming covariance. Infinitesimal gauge changes have zero curl. Changing rooted slices thus has no effect at this order. Quadratic transports, changes of local tree and higher clover terms cost $P_q^C t_q$ on the good set by Columns and Window of Microscopic words. The replacement of $\beta_s$ by $\beta_q$ in these $3K_q$ steps costs $P_q^C/x_q$ by (2) of Flow. The fermion end comparison and the $M-P$ pair identity act with color identity, with the full invariant tensor on the uncontracted slots. Thus the two Wick cancellations in Short Lemma 3 hold graph by graph with the same signs. Constant color rotations preserve the contractions, so even for a tensor without a description by traces, every surviving polynomial is a permitted invariant. A single remaining color argument cannot survive.
* With degree budget $\sum_{i\in I}\lfloor 2w_i/3\rfloor$ for a label set $I$, contractions lower degree and open steps preserve it. The estimates (16)–(22) of Short follow with the same bound on the number of paths, as in (7) of Microscopic words. Here the rates are the ones of Short (19) and the input stencil radii are fixed, so the total accumulated replacement error is at most $P_q^{C K_q} L^{C K_q} t_q$. This is $o(\epsilon_q^j)$ for each fixed $j$, since its logarithm is at most $C u_q^9-\tfrac12\log x_q$. For recovering coefficients use the full bound (10) of Microscopic words, also differentiating in the independent axial coordinates for curl slots. The extra tail $P_q^{C K_q}L^{C K_q}e^{-c'_{J_q} b_{q-K_q}}$ has the same decay. This uses the delayed reciprocal rate. All inverse color and stencil changes here involve boundedly many factors at fixed weights.
* In the open flat evolution, before Wick contraction, the leading reading is exactly (4) times the original vector up to the just bounded errors. Indeed the principal alias on a test of fixed polynomial degree gives the normalized $L^{-w}$ plus lower test degrees, by Columns section 2. The lower readings vanish at the input by the stencil construction. For the norm of this statement over many steps one must remove a **small but nonzero** reading mismatch of a comparison stencil. Use the compact right inverse from Supplement section 4, in the actual covariantized class. It exists here because the triangular readings of Columns are invertible, and the difference for the linearized forms is $P_q^C t_q$ plus the long coefficient tail. With the correction in place the zero-reading remainder $Q_s$ in the units $M_{q,s}^{w-4}$ satisfies
$$
       \frac{|Q_s|}{M_{q,s}^{w-4}}
          \le \frac{C_j}L\frac{|Q_{s+1}|}{M_{q,s+1}^{w-4}}+2C_j .
$$
The full $L^4$ child sum has already been used once. No per-step polynomial in $x_q$ is iterated on this remainder. This yields the required $P_q^C$ bound for the open readings and their finite Wick contractions at $q$.
* By (5) the top field block of $e_q$ equals (4) times identity plus a map lowering factor count by at least two, up to $O(\epsilon_q^2)$. Indeed the only other open terms of the same weight in an input stencil add curvatures with a factor $t_s$ per extra curvature. The other Wick terms contract at least one pair, and the lower field columns subtracted in the triangular solution do not raise factor count to this precision. After factoring (4), the lowering map is nilpotent in a fixed finite filtration. The remaining blocks of $E_q$ are triangular in field weight, also after profile shifts. This proves (2). The first possible nonconstant contraction within one label is in a term of four factors, of weight at least six in even parity and $13/2$ in odd parity. The extra symmetric color tensors at higher rank do not change this threshold.

For separated profiles replace each comparison mark by its column with (5). The linear remainder after matching is bounded by the gain of Columns for a change of start, and a difference in a joint term uses one changed label. In the proof of Short Lemma 5 the steps above $q+K_q$ pay the common separation exponent in section 2, while up to $q+K_q$ the gain is at least $M_{q+K_q,t-1}^{-1/20}$ times $P_q^C$ after the summable separated-step bounds. The lowest weight and the inverse exponents in this use are unchanged. Thus the scalar difference is $o(\epsilon_q^2)$. Using the retained-coefficient estimate at $q-K_q$ and the decay below $q$, the flat composition gives (28) of Short to $O(\epsilon_q^2)$. This is the free cumulant of the compared Wick polynomials at $t$.

Finally, at separated points the curl symbol has leading degree zero and the spinor symbol leading degree $-1$. The former follows from $H_t(0)=1$ and the latter from the graph pole in Bands with smooth projection. As in Short Lemma 3(d), for differentiated letters of dimensions $\Delta,\Delta'$ the error in the **absolute** kernel after multiplying by $\xi^{-\Delta-\Delta'}$, $\xi=a_t/a_q=L^{-2K_q}$, is at most
$$
             C'_j \xi\,|X-Y|^{-\Delta-\Delta'-1}
$$
in the units at $q$. This applies componentwise also at a zero of a continuum tensor. Every Wick line connects distinct supports. Telescope the products of the scaled kernels and then use the separated Riemann sum, as in Supplement section 5. The total error is $O(P_q^C L^{-2K_q}+\epsilon_q^2)$. Equation (3) follows on taking the graded partition sums of section 2. All the operations have the stated covariance since the stencils, contractions, compact reading changes and averaging in Columns have it.

## 4. Quantitative lower tests and free null coordinates

Let $\mathcal N^0$ be the coordinates $V$ that give zero beside all other separated free Wick polynomials. Let $\mathcal N$ be the coordinates that are multiples of identity beside all other separated interacting fields, with the scalar allowed to depend on the profile. The spaces are taken in the *full* coordinate list above.

More explicitly, first pass to the one polynomial
$$
                       DV=\sum_{w,\gamma}(-\partial)^\gamma v_{w,\gamma}
$$
with the free derivative. The null space of this operation on formal labels is spanned by the profile integration-by-parts relations. Then quotient the target by the ideal generated by the linear equations $\gamma\cdot\partial X=0$, $\partial_\mu F_{\mu\nu}=0$ and their derivatives, with $dF=0$ already imposed. The kernel of this composite is precisely $\mathcal N^0$. To see the converse to the immediate inclusion, a zero beside all separated fields has zero norm against its reflection in a disjoint half space. Take a bump there and vary it. In each particle number the Fourier coefficient is the polarization of $DV$ on plane waves of independent colors and null momenta. Fermionic variables are polarized by the alternating multilinear map on their slots. Vanishing of the reflected norm implies vanishing on the continuous positive-energy modes and hence by polarization on their span. Scale each momentum independently to separate each jet degree. At fixed jet order the two polarizations of the Maxwell field and the two spinor classes span precisely the irreducibles tabulated in [Operator counts](operator_counts.md). This follows also from the Zariski density of the real massless shell in the complex cone and the irreducibility calculation there. Thus the polynomial tensor is zero on all on-shell jet slots. Split the linear jet spaces into the constrained subspace and a complement. The kernel in the symmetric and exterior algebra is the ideal generated by the vanishing linear forms on the constrained space, by expansion in this basis. Haar averaging restores the invariant coefficient tensors. This proves the assertion, including odd coordinates without ever evaluating them as commuting variables.

In particular, choose any complement $B$ of $\mathcal N^0$ in $\mathcal V$. A **finite** list of separated tests $L_j^0$ consisting of smeared reflected correlations against other free fields gives an injective linear map on $B$, with lower singular value $c_B>0$. Indeed their common kernel there is zero, and one can reduce the kernel dimension one test at a time. Center the first variable in these correlations. Scale the tests by (2) and use (3) including the singleton bound. The resulting functionals $L_j^{(q)}$ on $V$ with first insertion $O(I_q V;f_j^{(q)})$ satisfy
$$
      \left(\sum_j|L_j^{(q)}(V)|^2\right)^{1/2}
                   \ge c_B\|\operatorname{pr}_B V\|-C_B\epsilon_q\|V\| ,
                                                                    \tag{6}
$$
where $\operatorname{pr}_B$ has kernel $\mathcal N^0$. It follows that
$$
    \dim(\mathcal V/\mathcal N)\ge\dim(\mathcal V/\mathcal N^0),\qquad
    \operatorname{dist}(V,\mathcal N^0)\le C\epsilon_q\|V\|
                       \quad (V\in I_q^{-1}\mathcal N).             \tag{7}
$$
The first relation uses injectivity on $I_q B$ for one sufficiently large $q$. For the second use that a multiple of the identity drops out of the centered correlations. The upper bound on the dimension still requires the actual field equations.

At weights $3,7/2$ the dimensions are six and 24 and there are no lower fields in the respective parity. There is no free null coordinate. At a fixed nonzero separation the two matrices are, up to nonzero scalar and basis factors, respectively
$$
                d\,\bigwedge\nolimits^2 \mathsf S,\qquad
                d\,\mathsf F\otimes\mathsf S ,
$$
where $\mathsf S$ and $\mathsf F$ are the spinor and two-form kernels without color. The first single-slot matrix is invertible by the Clifford identity, the second is proportional to the two-form action of reflection in the displacement direction, by differentiating the scalar kernel. Hence all these fields give nonzero separated readings in the interacting limit. In particular the charge $+1$ spinor $\gamma(F)\cdot X_+$ of Current has a nonzero pairing with a suitable reflected spinor. For the first lower bound choose $q$ fixed large, then take the period sufficiently large, then the depth beyond its onset. The same fixed profiles work by convergence. This order avoids any estimate of a finite-volume massless inverse.

Finally take finitely many linearly independent free vectors created in an open half ball. Place $z_q$ on the reflection plane and apply (3) to each reflected matrix entry for single fields. The limiting Gram determinant is positive, so for sufficiently large $q$ the corresponding vectors in the interacting reflection space are independent. The argument also permits finite products with mutually separated supports inside the ball. There are arbitrarily large such lists in each parity already from the weight $3$ and $7/2$ fields. For example use distinct positive time translates of a nonzero bump in the ball with nonzero two-particle wave function on an open set. A finite relation would force a linear combination of exponentials of the total energy to vanish on an interval. Thus both parity subspaces are infinite dimensional.
