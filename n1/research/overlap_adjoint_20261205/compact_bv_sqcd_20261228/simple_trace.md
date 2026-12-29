# Fixing the trace and the action derivative at simple color

## 1. Claims and inputs

Use [Running](simple_running.md) with its inputs, including [Flux](simple_flux.md), and the conventions of [Periodic comparison](simple_periodic.md). Use the revision cited by [Start](simple_start.md). The additional parent arguments used below are [Algebra](../overlap_supercharge_algebra_dec25.md) sections 5–7, [Coinciding](../overlap_coinciding_ward_dec25.md) sections 1–3 and [Trace](../overlap_trace_action_dec26.md) sections 2–6. All statements on the interacting limit are conditional on the indicated estimates. The dimension and charge here are for the simple group in Start. In particular the two scalar bilinears need not have the same cyclic charge. For the estimates in a box we use a point with $D_{A,i}>0$ and common convergent subsequences as in Flux and Running.

Take the centered tensor $\Theta$ of Flux, normalized by its translation flux on the six bilinears. The following hold.

* In a box and on four-space its trace $\theta$ is **nonzero** as a class of local fields. Both top components and both spinor traces in Flux (9) are nonzero. The supercurrent multiplet closes and the mixed flux translates every member, with Algebra (32)–(33) in the normalization of Flux.
* Let $\mathsf P_N(g)$ put one quarter of $1-\operatorname{Re}\operatorname{tr}_L(U_p)/l$ at each corner of the plaquette $p$, multiplied by the test there, summed over all plaquettes. No lattice volume factor is inserted. At fixed physical period, for every separated spectator word $W$,
$$
    \lim_N\omega_{A,N}^{\rm c}(\mathsf P_N(g);W)
       = B^{-1}\omega_A^{\rm c}\big(\theta(g);W\big),\qquad
      B=\frac{3}{8\pi^2}\frac{2l h^\vee}{\ell_L}.                    \tag{1}
$$
Here $\omega^{\rm c}(A;W)$ denotes the covariance with the **whole** spectator. It follows also in the iterated four-space limit. The local contact information used in proving (1) is more limited than an equality of unextended products including their diagonals.
* With $e_i=-\mathfrak m/a$ from Flux (4), $r_i=D_{P,i}/D_{A,i}$, on this same subsequence,
$$
      \partial_\delta r_i
              =-\frac{4\beta'_\infty}{B}\,3^{4i}\,e_i r_i,\qquad
                \frac{398}{399}\le\beta'_\infty\le\frac{400}{399}.    \tag{2}
$$
The derivative on the left is of the analytic ratio. Even at $r_i=0$ the equation before division is meaningful. The number $\beta'_\infty$ is that in Running (4). A common limit of the bare derivative has to be taken before comparing different periods.

Here and below $O(v;f)$ includes the physical normalization of Running. We write $M(f)$ for its parity-even scalar bilinear with $v=(1,1)$, reserving subscripts on $M_{s,q}$ for scale ratios. Write $G(r)=\omega_A(M(f_r)M(g_r))$, $\widehat G=r^{-2}G$, $T=\log(1/r)$, with the two nonnegative, disjoint tests of Running (3). Center their rescaling at the origin of a chart. In particular on whole intervals $T_j\le T\le2T_j$ with $T_j\to\infty$ we have, uniformly,
$$
                 \widehat G(T)=(b+o(1))T^{-2},\qquad b>0 .           \tag{3}
$$

## 2. Symmetries and the dilation test

Use the proper signed spin permutations and the linear reflection $\varpi$ of Trace (5), acting on the fermion by $i\Gamma\gamma_4$ for reflection of axis 4. Call the resulting finite symmetry group $\mathcal H$. The Clifford identities there give preservation of the quadratic form and of the volume element on every color. The reflection on links preserves the weight by inversion, independently of whether $L$ is self-dual. Equivariance of the fitted arrays follows as in Running from the paired placements and the equivariant right inverses. Scalar subtractions, including [Positive products (8)](simple_positive.md), preserve it.

For the transformation of $\Theta$, the reflected current is a conserved current of opposite output spin, hence proportional after the spin intertwiner to the other current by uniqueness in [Conservation](simple_breaking.md). The nested flux relation therefore transforms the vector $\mathsf p$ of Flux (3) by reflection up to a common factor. Indeed the spinor matrix $t^\nu$ is taken to the reflected vector up to one common factor, and exchanging the odd entries preserves the anticommutator. The factor is one by testing on the two scalar bilinears, on which $\mathsf p$ is translation. This proves covariance of the flux on **all** words before any further identification of $\mathsf p$. For the proper group use the same argument with the same output spin. The difference of the transformed and original tensors has zero flux. The two free tests on $\varphi,\Lambda$ of Flux section 4 prove equality of classes. Averaging thus gives representatives at the reference in which the tensor, with its two indices, is $\mathcal H$-covariant. Subtract its mean.

The invariant, neutral, inversion-even raw directions of weight at most four, apart from constants, are
$$
                  \sum_p F_p\cdot F_p,\qquad
                  \sum_\mu X^T C\gamma_\mu\nabla_\mu X .             \tag{4}
$$
Here $p$ denotes the six plane labels. There is no color invariant linear form. A word of three letters has weight at least $9/2$, and the metric is the only two-letter contraction. Signed permutations leave just the sum of squares on the two-form, with the orientation contraction odd under $\varpi$. On $X\nabla X$ the neutral slot pairs have opposite chirality. The two vector contractions are the Dirac and axial ones and only the former is even. Derivatives of neutral vector bilinears give only the axial divergence in the invariant proper scalar. This argument counts the equation direction before imposing its relation. The charged weight-three scalars have no neutral part, also at $m=4$. On the span of these two scalars $\varpi$ interchanges them. In particular the invariant line under $\mathcal H$ in the **charged** scalar pair is $\mathbb C M$.

Suppose $\theta$ is zero as a class. The centered $\Xi_\mu(x)=x_\nu\Theta_{\mu\nu}(x)$ is conserved away from other insertions. For a cutoff $\chi$ equal to one near a compact test $h$ in a ball we claim
$$
      \Xi_\mu(\partial_\mu\chi) M(h)
         =-M\big(\partial_\nu(x_\nu h)\big)+\Delta M(h)              \tag{5}
$$
in all separated tests outside the cutoff. We give details that will also allow an insertion on a diagonal in section 4.

Use the continuous partition of Flux section 2 with inner profile $\zeta$ of integral one and zero first moments, and shell cutoff $\phi$ equal to one near it. The centers are $z$, the scaled variable is $y=(x-z)/a_q$. In each summand take the shell at $z$ by conservation and split $x=z+(x-z)$. The first term is the first term of (5) since $\mathsf p$ translates $M$, and the first moments give the affine function exactly. For the second term we have the pair of $\Theta$ on $y_\nu\partial_\mu\phi(y)$ and $M$ on $h\zeta_z$. Both individual insertions are centered. There is no power of $a_q^{-1}$ on the shell. Put $H=M_{0,q}$ and use an interior $q$. In the thin normalization of [Local generation](simple_generation.md), section 2, the pair costs $C H^{-1+2\eta}$, $\eta=1/100$.

Here only a tuning through three is needed. Without a singleton tuning, each even singleton has at least the exponent $3-\eta$ below $q$ after removal of its extracted scalar. Use (4)–(5) there with $b=3$, $\theta_{12}=4-3\eta$, subtracting one thin field on a probability profile. The norm of the map to $\ell_3$ is bounded by $P_q^C$ by the geometric sum in (5) there. The inverse for this single thin field has the same bound by the one-label test (6) there. The connected scalar of the pair is zero by charge. In a centered value the correction from centering the two inputs uses the product of the two singleton bounds, which is smaller than the pair bound. The mixed cover with any external word gives after integration an error
$$
        C P_q^C H^{4-1+2\eta-4+4\eta}=o(1).
$$
This uses Local generation section 2, item 5, directly at zero in a fixed box or with the reflected-cell bound on four-space. Taylor expansion of $h$ at $z$ is as in Flux (2). Derivative terms carry at least one extra $a_q$ and disappear by its fixed-coordinate estimate, since the least output weight is three. Profiles may be translated after taking the limit at fixed $q$ as in that proof. This gives a weight-three map, with no unit term by charge. Testing on the fixed separating words gives convergence of its coefficients, since the expression being approximated is independent of $q$. Equivariance gives the scalar $\Delta$ on the line just described.

Scale (5) itself with the tests of [Short distances](simple_short_distance.md). After the invertible normalization on the even mass line, Flux section 4 gives the free tensor limit translating both letters, and (5) becomes its affine flux on the free bilinear. Each spinor contributes $3/2$. For instance this is obtained from the free Dirac dilation current by inserting $x\cdot\partial+3/2$ in the translation Ward calculation, with the extra $3/2$ fixed by the one derivative in the quadratic density of weight four. The symmetric improvement gives the same current flux since the antisymmetric spin current contracted with the dilation matrix has zero trace. The free two-point test (16) of Running is nonzero. Thus $\Delta=3$ exactly. No diagonalization assumption on the two charged fields is necessary.

The total shell around $M(f_r)M(g_r)$ now gives
$$
        \omega_A\big(\Theta_{\mu\nu}(x_\nu\partial_\mu\chi)
                      M(f_r)M(g_r)\big)
             =r\partial_r G-2G=-r^2\partial_T\widehat G.              \tag{6}
$$
The shell on the left is fixed, centered and separated from the shrinking pair. Divide by $r^2$. Its value is $O(e^{-c T})$ on the intervals in (3). Indeed the mixed bound of Short distances section 2 for normalized fields gives $C P_q^C M_{0,q}^{-14/5}$, using the bottom-array estimate of Flux section 2 in a fixed box. Restoring the two singletons by Running (17) costs $C_\eta M_{0,q}^{-2+\eta}$ together. The inverse powers of $r/a_q$ and the seminorms are covered by $P_q^C$ as in Running section 6. The disconnected product vanishes. Integrating (6) on $[T_j,2T_j]$ contradicts (3), since the two endpoint values differ by $(3b/4+o(1))T_j^{-2}$. This proves $\theta\ne0$.

The two combinations $\theta\pm\tfrac32\partial\cdot R$ in Flux (9) are exchanged by the linear reflection, since the neutral vector is axial. Neither can vanish. Thus $r,\bar r,\mathcal F,\overline{\mathcal F}$ there are all nonzero. This inference is about **classes**, independently of the current one-point term.


## 3. Closure on the multiplet

Write $\mathfrak M$ for the span of $\varphi,\bar\varphi,\Lambda,\bar\Lambda,\mathcal F,\overline{\mathcal F},R,J,\bar J,\Theta$ and their derivatives. We apply the spin identities in Algebra Theorem 4. Explicitly put $\mathsf D=\{\mathsf q,\bar{\mathsf q}\}$ and $\mathsf D'=\mathsf D-a\partial$ in bispinor indices. Jacobi and the two vanishing same-chirality brackets give
$$
      [\mathsf D'_{\alpha\dot\alpha},\mathsf q_\beta]
                      =\tfrac12\epsilon_{\alpha\beta}\mathsf Z_{\dot\alpha},
   \qquad
      [\mathsf D'_{\alpha\dot\alpha},\bar{\mathsf q}_{\dot\beta}]
                      =\tfrac12\epsilon_{\dot\alpha\dot\beta}
                                                    \bar{\mathsf Z}_\alpha .
$$
First work modulo scalars. The difference $\mathsf D'$ kills $\varphi,\bar\varphi,R$ by Flux. Apply $\bar Q$ to $\theta+\tfrac32\partial\cdot R$ using the mirror equation of Flux (9) and $\bar Q\overline{\mathcal F}=0$. Conservation of $\bar J$ gives $-2\bar r\,\slashed\partial\Lambda$ as in Algebra (34) step 2. Division by $\bar r\ne0$ gives $\bar Q\mathcal F=2a\slashed\partial\Lambda$. This and its mirror give $\mathsf D'=0$ on both spinors and both tops by the two-dimensional alternating identity. Next
$$
    \mathsf D'_{\alpha\dot\alpha}J_{\gamma\dot\gamma\beta}
       =\tfrac12\epsilon_{\alpha\beta}\mathsf Z_{\dot\alpha}
                                             R_{\gamma\dot\gamma}.
$$
The contraction with $\epsilon^{\beta\gamma}$ on the left is already zero on the spinor trace, so $\mathsf ZR=0$, and likewise $\bar{\mathsf Z}R=0$. This gives the currents. The two mixed current formulas of Flux (9) now require $\mathsf D'_{\alpha\dot\alpha}\Theta_{\gamma\dot\gamma;\beta\dot\beta}$ to be antisymmetric in both $\alpha,\beta$ and $\dot\alpha,\dot\beta$. Symmetry of the tensor forces zero. In the last step of Algebra Theorem 4 the spin identities are universal identities in $t,\epsilon$ and the derivatives of a conserved vector-spinor. In particular in its conventions
$$
     Q\Theta_{\mu\nu}=-\tfrac12\sum_\lambda
       (\mathsf S_{\mu\lambda}\partial_\lambda J_\nu
                   +\mathsf S_{\nu\lambda}\partial_\lambda J_\mu),
           \qquad \mathsf S_{\mu\lambda}=[\gamma_\mu,\gamma_\lambda]/4
$$
with the corresponding barred formula. The same-chirality actions on the currents are the derivatives of the respective opposite scalars in Algebra (33), with coefficients $2ra/3,2\bar r a/3$. This proves closure with the same tensor relations. It uses no classification of higher-color tensors.

For the mixed bracket the only possible additive scalar among these fields is on $R$, by parity, charge, inversion and differentiation. It vanishes by Flux section 4. Hence the identities of **fluxes** $\mathsf D=a\partial$ on this list hold beside arbitrary separated words, including the empty word. The scalar in a single mixed current variation need not vanish in a box. The extension of the transformation laws to a Hilbert space is a separate issue.

## 4. A contact with a scalar mass

At fixed period use the product prescription $\mathcal T$ of [Columns section 5](simple_columns.md) with Positive products (8). Use the chosen covariant representative for $\Theta$, subtracting also its full $A$ mean. At finite cutoff use the finite $A$ mean, and the product involving $\theta$ means the **trace of this product**. The goal is
$$
 \begin{split}
   H(T)&=r^{-2}\omega_A\big(\mathcal T(\theta M M)
                                      (1\otimes f_r\otimes g_r)\big)\\
       &=-\partial_T\widehat G+c_0\widehat G+O(e^{-cT})              \tag{7}
 \end{split}
$$
on (3), with one constant $c_0$ independent of $T$. No change of scheme at different $T$ is taken in this formula.

For a single adjacent $M(h)$, consider
$$
    \mathcal T(\Theta_{\mu\nu}M)
                 (\partial_\mu(x_\nu\chi(x))\,h(y)).
$$
Here and in this paragraph $x$ is the tensor variable, $y$ the mass variable, $\chi$ is one near $\operatorname{supp}h$, and the word outside is separated. Sum the two indices. The expression is independent of the extension of the cutoff by conservation at separated points. Its local value has the form of (5) with a possibly different constant $\Delta_{\mathcal T}$.

Here is a verification of this special case of Coinciding Theorem 1, including the estimate on the diagonal. Partition $h$ at scale $q$ as for (5) and replace the cutoff separately in each piece. The part with $z_\nu$ is still the ordinary translation flux since its derivative has disjoint support. What remains now uses
$$
            \partial_\mu\big((x-z)_\nu\phi((x-z)/a_q)\big)
$$
as tensor profile. It is a fixed shape, with no inverse power of $a_q$. It can overlap the inner shape. In the construction with the two labels as a group there is **no pair scalar** by charge. The only new subtraction is a single weight-three field, with no derivative, by $w_I=3$. The one-label subtraction for the tensor is replaced by centering. Thus after the integrated scalars are removed in the recurrence, the small term from centering the inputs again uses the product of the two singleton estimates.

For clarity, for the connected group the $s=q$ bound before centering, in absolute sum about the new root, is $C_\eta H^{-1+\eta}$ with $H=M_{0,q}$. Indeed remove the Taylor coefficients of $h$ first. At $s\ge q$ the profiles have uniformly bounded scaled seminorms up to $P_q^C$ since $\rho_s/a_q\le b_q^2$. Columns (6) for the subset and $w_I=3$ gives the claimed bound at $q$ per retained root, absorbing $P_q^C$ in a slightly enlarged $\eta$. In its proof only derivatives of the joint profile in the norm at the **current** level are needed. For the sum from $t<q$ in $v_q$ it is the coefficient bound $|z_t|\le C_\eta M_{0,t}^{-1+\eta}$ on the undecorated profile from Columns that is propagated. The common diagonal evaluation is then inside the support of the inner bump. Thus no derivatives at the coarser scale are being charged to it. To pass to absolute sum at $q$ join both descendants to the center as in Local generation section 2, item 1. Only a power of $b_q$ is lost, also for an array extending out of the ball, by the exponential cover. No contribution with a new anchor outside both supports is counted without that cover. The same bounds with the appropriate weights apply to the two unjoined groups.

Below $q$ use the actual propagated subset as initial data, with no new change of its bare counterterms. Its recurrence is exactly Local generation (4), with only the two singleton groups in the forcing. In particular there is no need for the free **two-label** comparison at coincident points. The norm of the subtraction through three is controlled by the one-label inverse as in (5). This gives the same error $o(1)$ there. At a fixed box all estimates for the centered remainder with an outside word use only the bound at zero and the mixed cover. The integral, Taylor errors and fixed test separation of coefficients are now precisely those of (5). This proves the claimed local value. Equivariance used for the zero-order term is equivariance of the **summed** two indices. Thus the coefficient is a scalar on $\mathbb C M$ even at $m=4$.

For two masses on disjoint supports split the cutoff into the sum of two cutoffs equal to one near the respective supports, differing from the original only away from both. The extra distribution on the latter set is zero by conservation. One obtains
$$
 \begin{split}
  &\omega_A\big(\mathcal T(\theta M M)(\chi\otimes f_r\otimes g_r)\big)
       +\omega_A\big(\Theta_{\mu\nu}(x_\nu\partial_\mu\chi)
                                                   M(f_r)M(g_r)\big)\\
  &\hspace{30mm}=r\partial_r G-8G+2\Delta_{\mathcal T}G .
 \end{split}
$$
The shell and the remaining insertion with $1-\chi$ are bounded as in (6). This proves (7) with $c_0=2\Delta_{\mathcal T}-6$. Neither (7) nor the next argument assumes a traceless tensor or a normalization of its mass contact.


## 5. Two raw directions

Return to the finite lattice. Both $W_{\beta_{\rm bare}}$ and the collar are those of Start (1),(4), with bare derivative $\beta'_N$. All bare coefficients of an observable, the overlap kernel and the collar are held fixed. Consequently
$$
       \partial_\delta\omega_{A,N}(W)
             =-\beta'_N\omega_{A,N}^{\rm c}(\mathsf P_N(1);W).        \tag{8}
$$
This differentiates the original normalized integral. Subtracting a fitted common vacuum constant before division gives the same result.

For $\mathsf Y_N(g)$ take the charge-zero projection of the summed fermion scaling equation at the marked point, with $h_N^{-2}$ in front. In the notation of [Equations (2)](simple_equations.md), write $\mathsf P_i=(X^TC)_i$ and use
$$
    \mathsf Y_N(g)=-h_N^{-2}\sum_i g(a_N o_i)
                                  [L_i\mathsf P_i]_0 ,                \tag{9}
$$
where $o_i$ is the site of the spin-color coordinate $i$. The unprojected local term is $X^T C DX$ plus its same-site bracket $\operatorname{Tr}_{o_i}(1-D)$ after summing internal indices. The bracket is essential, even when the measured claim is only about covariance. This definition uses the letter order in Equations and in Trace (7).

With no spectator $\mathsf Y_N(g)$ has zero mean in each spin. With spectators away from the mark, (3) of Equations gives an exponentially small covariance. Indeed resolve the spectator into charges. For charge zero we may omit the projection in the expectation. Otherwise both sides of the desired bound vanish by charge, and in the first case the right side of (3) uses an exponentially small kernel across the separation. The fixed-box bounds for rooted marks absorb the polynomial cost in $1/a_N$, also after a fixed number of deletions.

With two bare mass representatives on disjoint supports,
$$
    \omega_{A,N}\big(\mathsf Y_N(1) M(f) M(g)\big)
          =4 h_N^{-2}\omega_{A,N}\big(M(f) M(g)\big)
                                                +O(e^{-c/a_N}).       \tag{10}
$$
To check this keep only the components of the mass pair with **total** charge zero. When $m>4$ this keeps the opposite-sign products. At $m=4$ both signs may be used in each slot independently. In each retained product delete the first projection of (9) inside the expectation by the charge rule. By (3) of Equations the sum over the sites of the mark replaces each letter by
$$
                (X^T C(1-D)C^{-1})^T=X-DX
$$
in its original place, with the left deletion sign undone by reordering. There are four identity terms. Applying (2) of Equations to the other term gives either an exponentially small kernel between the two supports or a local bracket leaving just the other mass times a link function. The latter vanishes by its nonzero charge. This proof also explains why applying (10) to *unprojected* operators in a single same-sign component for $m>4$ without first restricting the total charge could give spurious terms.

We claim a bare decomposition
$$
    -\beta'_N \mathsf P_N(g)=x_N O_N(\theta;g)
                  +y_N\mathsf Y_N(g)+\mathsf Q_N(g)+\text{number},
     \qquad |x_N|+|y_N|\le C_\eta M_{0,N}^{\eta}.                     \tag{11}
$$
For any small $\eta>0$ the one-label arrays of the remainder and the input to each corresponding scalar extraction, in the $A$ history, satisfy the weaker sufficient estimate
$$
                   C_\eta \|g\|\,M_{0,N}^{\eta} M_{s,N}^{-1/3}       \tag{12}
$$
at a level $s$. Here and below $\|g\|$ can use a fixed finite number of scaled derivatives as in Columns. Level-only powers $C_\eta M_{0,s}^\eta$ can be absorbed by reducing the initial $\eta$.

To prove this take the reference at zero, and apply the linear expansion of Equations section 4 with $w_*=4$ to each raw density. For the plaquette use the quadratic vanishing and the flagged bound of Columns section 2. For (9) use the gluino equation multiplied by one letter, with the overlap expansion and derivative bounds of Equations section 3. These are bounded bare marks up to the permitted $M_{0,N}^\eta$. Their coordinates involve only (4) by symmetry. In particular the normalized equation has a nonzero Dirac coefficient at tree order by $2D(p)=i\slashed p+O(|p|^2)$. Its scalar bracket has no constant-order reading in (4) since the curvature powers in it cost $t_N^2/h_N^2=o(1)$. The tail correction to the reading is bounded by the last-step sum in Equations after (5), which tends to zero. For a fixed initial index with the same ratio repeated arbitrarily often it suffices to choose that ratio so the geometric sum is smaller than half the tree bound. The step products on (4) and their inverses have norm at most $C_\eta M_{0,N}^\eta$ for the schedule of Running by Columns (1). Thus the coordinate norm at the reference for (9) is at least $c_\eta M_{0,N}^{-\eta}$. The remainder estimate following Equations (5) gives $C_\eta M_{0,N}^\eta M_{s,N}^{-1+\eta}$ for each raw mark after a scalar. For a scalar extraction the estimate is made once on the **input**, with the one-step loss absorbed in the level power since the ratios grow slowly.

Each limit point of the normalized reference equation direction is null by (9) with separated spectators and this bound, using the mixed cover as in Equations (8). By section 2 the vector $\theta$ has nonzero class. Hence it and the normalized equation form a basis of (4) with bounded inverse for large $N$. Expanding the reference vector of $-\beta'_N\mathsf P_N$ in that basis gives (11). The loss of a fixed number of arbitrarily small powers still gives (12). The profiles are common in (11). Indeed the reference in (4) includes all allowed profile derivatives counted in the full weight, and there is no extra direction of this symmetry for one such derivative.

## 6. The derivative on a mass pair

At fixed disjoint profiles, with the bare coefficients as in Running (4), (8)–(12) give a single number $c_N$ independent of these profiles such that
$$
       \partial_\delta G_N(r)=x_N\omega_{A,N}\big(
                   \mathcal T_N(\theta M M)(1\otimes f_r\otimes g_r)\big)
                   +c_N G_N(r)+o(1).                               \tag{13}
$$
Here $r$ is fixed as $N\to\infty$. We give the estimate behind the replacement of the bare products.

First for $\theta$ the covariance subtracts its mean. In the subtracted product the only new terms that can survive are on each of the two separate pair diagonals. The mass and tensor have total charge $\pm2$, so a pair numerical subtraction is impossible. Each field subtraction is at a single site, of weight three, without a derivative, by Columns (6). Since $g_\theta=1$, equivariance under $\mathcal H$ gives a common multiple of $M$ on the other test. This uses the **same finite** weight-three representatives, since the lifted columns at the starting level there are the original raw stencils and the map on their invariant line is invertible. Terms containing both mass supports vanish. This accounts for the possible mass multiple and (10) accounts for $4h_N^{-2}y_N$.

For the remainder in (11), remove its singleton numerical terms in the covariance. Use the same pair construction assigning it weight four. Its forcing against one mass has the bound
$$
  C_\eta M_{0,N}^{2\eta} M_{s,N}^{-1/3} M_{0,s}^{-1+\eta}
      = C_\eta M_{0,N}^{-1/3+2\eta} M_{0,s}^{-2/3+\eta} .             \tag{14}
$$
This follows from (12), the single mass estimate and Columns section 5, absorbing an adjacent ratio and the connected-operation constant in the small powers. In the downward recurrence through weight three the zero-reading remainder costs at most $C_\eta M_{s,t}^\eta$ from $t$ to $s$, since the next weight is four. This is summable against $M_{0,t}^{-2/3+\eta}$. In the upward recurrence the inverse at weight three gives $C_\eta M_{t,s}^{-1+\eta}$ from $t$ to $s$ and the same bound (14) results after enlarging the small powers. The weight-three counterterm is again on the same line. Joins seeing both separated masses have the cover $C_r\exp(-c_r M_{0,s}^{19/20})$ which pays every fixed polynomial in $M_{0,s}$, including the sum over roots for scalars. If the masses joined first, retain the cover at that earlier join. Consequently all terms containing the distinguished label in the subtracted covariance are $O_r(M_{0,N}^{-1/4})$ for small enough $\eta$ at fixed period, by the bound at zero. The same proof for a single separated $W$ in (11), without contact subtractions involving the distinguished label, gives convergence of its remainder to zero. This proves (13). We have not subtracted two separately fitted values and then tried to estimate their difference.

## 7. Reading the coefficient

First $x_N,c_N$ are bounded on the given sequence. If their maximum modulus tends to infinity on a subsequence, divide by that maximum and take a further limit with coefficients $x_*,c_*$ of maximum modulus one. For every sufficiently large fixed $T$ in (3) the left side of (13) divided by the maximum tends to zero by Running (3)–(4). Therefore
$$
                  x_* H(T)+c_*\widehat G(T)=0
$$
there. If $x_*=0$ this is impossible. Otherwise (7) implies $\partial_T\log\widehat G=$ constant $+O(T^2 e^{-c T})$ on each interval. Integrating on $[T_j,2T_j]$ gives a constant times $T_j$ plus $o(1)$ on the right, and $-2\log 2+o(1)$ on the left, also impossible. Here the logarithm is of the positive pair, or the branch about its positive leading value from (3).

On any convergent subsequence of the coefficients the limit of $r^{-2}\partial_\delta G_N(r)$ therefore exists by (13). Denote it by $\widehat G'$. Equations (7),(13) give
$$
          \widehat G'=-x_*\partial_T\widehat G+
                   (c_*+x_* c_0)\widehat G+O(e^{-cT}).
$$
By Running (4) its ratio to $\widehat G$, integrated on the same interval, tends to $-2(\beta'_\infty/B)\log2$. The last equation gives $2x_*\log2+(c_*+x_*c_0)T_j+o(1)$. Thus
$$
                c_*+x_*c_0=0,\qquad x_*=-\beta'_\infty/B .
$$
This holds along every such subsequence. Using (11) beside separated spectators, (9), (12) and $\beta'_N\to\beta'_\infty>0$ proves (1).

Finally at finite cutoff differentiate the ratio before taking any limits. By (8) in quotient form,
$$
        \partial_\delta r_{i,N}
           =-\beta'_N (w_{P,N}-r_{i,N}\omega_{A,N})(\mathsf P_N(1)).
$$
The derivative converges by the common holomorphic limit near the point. In (11) the whole equation (9) has zero expectation in either spin and all common numbers cancel. With $g=1$ the bound (12) meets Periodic comparison (5) since
$$
          M_{0,N}^\eta M_{s,N}^{-1/3}
                  = M_{0,s}^\eta M_{s,N}^{-1/3+\eta}.
$$
That argument includes the extracted scalar difference. Flux (4) now gives $4x_* r_i e_i\,3^{4i}$ for the limit. This is (2). In particular for the defining doublet of $\mathrm{SU}(2)$ the multiplier in (1) is $\pi^2/3$, and for the defining triplet of $\mathrm{SU}(3)$ it is $4\pi^2/27$.

[Finite checks](check_simple_trace.py) test the local scaling equation with all its deletions, the two charge cases, the normalization from the integrated identity and the signs in (2). They do not verify the analytic estimates.
