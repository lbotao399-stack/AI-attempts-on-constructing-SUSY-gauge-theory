# A trace insertion against two charged masses at overlapping supports

There are two different finite coefficients here. The first is the coefficient of the literal kinetic equation in the microscopic integral. For the constant trace profile and **two bare masses of the same chirality** the insertion is exactly $4h^{-2}$ times the ordinary pair, even on coincident supports. For a general pair there is a signed cross contraction. The second is the diagonal correction in the fixed-reference response of the **subtracted** pair. It is
$$
                 \boxed{xK-\dot S+A^{\mathsf T}S+SA}.
$$
Sections 1–4 give the finite-cutoff proof. Section 5 gives a separate determination of the completed scalar-channel contacts of a null trace from five matrix readings. The mixed second derivative needs only one centered reading.

The equation of motion, charge selection, common source construction and analytic limit theorems used below are the published inputs identified by row number in `SOURCES.tsv`. The eight Lean modules verify the finite algebra, entrywise real derivatives, reconstruction and uniqueness described below. They do not construct the physical measure or prove the analytic inputs.

## 1. Literal trace and microscopic coordinates

Use the original massless, four-axis antiperiodic trajectory at a fixed physical period. Use the same admissible links, gauge exponent, centered slots and ordered integral throughout. The matched endpoints have equal spacing and bare coupling, with depths chosen by the original schedule (row 19). Use a common choice satisfying the original trace-action hypotheses whenever invoking that result. No statement about an arbitrary coupling-dependent choice of subsequence is needed.

The measured trace is $\theta=\sum_\mu\Theta_{\mu\mu}$. Its old equivariant lift is fixed by Trace action, Lemma 2(c). Algebra (16)–(18) gives the class
$$
             V=\theta+(\bar r F+r\bar F)/(2a_{\rm alg})=0.
$$
The common stress class is the transfer in Older fields, Corollary 3. An identity of classes tests separated words. It does not specify all three microscopic representatives in the displayed sum (rows 9–10, 21). In particular the kinetic row below is a term in the decomposition of the action derivative, with its own coefficient. We never set $V=Y$.

Take the ordered charged mass basis of Running (1), $\tfrac12 X^{\mathsf T}CP_\pm X$. Each individual stencil uses two letters of one chirality since $C$ commutes with chirality. The actual physical weights in operator order include the sign from the two centered field-order letters (rows 13–14, 17–18). Equivalently use increasing pairs of slots and their skew-matrix entries, with no extra half. At the reference point pass to a common basis of both mass inputs by Matching (1)–(2), including volume, wave factors and stencil conversion (row 20). The fixed-reference doublet may mix the two bare chiralities. The same-chirality conclusion below applies to the individual **bare** components before this mixing. Charge gives zero singleton expectation and zero averaged mass singleton subtraction.

## 2. Four-letter computation with no support restriction

Work first at fixed links with undivided ordered matrix elements. Denote these by $F_{abcd}$ on four letters and $P_{ab}$ on two. Here $F_{abcd}$ is unrelated to the top component above. Put $B=(1-D)C^{-1}$. Skewness of $C,CD$ gives
$CB=1-D^{\mathsf T}$ and $B^{\mathsf T}=-B$, without inverting $D$. Both deletions (1) gives
$$
 \sum_s D_{is}F_{sabc}=B_{ia}P_{bc}-B_{ib}P_{ac}+B_{ic}P_{ab}.
$$
It uses left deletion and $X_i\Omega_+=0$ as corrected in the erratum (rows 13–16). The same equation on five letters, after moving $DX$ past the first $X_s$, gives the terms in `Deletion.inserted`. Its first term is the self bracket $-\sum_{s,i}C_{si}B_{is}$ times the original word. This is exactly the subtracted $\sum_o \tau_o$ in Trace action (7). On the empty spectator list it cancels the full insertion. For the charge-zero spectator word the projection in (7) can be removed before applying the equation. These statements hold on the allowed configurations, including those with zero unmarked matrix element.

Contract each remaining term with $CB=1-D^{\mathsf T}$. Moving the replaced letter to the front has signs $+,-,+,-$. Each identity hit restores the same ordered word. Applying the three-letter equation to the other terms gives twice each unordered deletion pair, with the original order of the two survivors. For $a,b$ of one chirality and $c,d$ of one chirality,
$$
 \begin{split}
 h^2\langle Y(1) X_a X_b X_c X_d\rangle
   &=4 F_{abcd}+2Z_{abcd},\\
 Z_{abcd}&=B_{ac}P_{bd}-B_{ad}P_{bc}-B_{bc}P_{ad}+B_{bd}P_{ac}.
 \end{split}
$$
Indeed the two internal terms $-2 B_{ab}P_{cd}-2 B_{cd}P_{ab}$ vanish by charge two modulo four on the survivors. If the two pairs also have the same chirality, **every** $P$ above vanishes. For opposite chiralities the cross entries of $C^{-1}$ vanish, so the surviving kernel is exactly $-DC^{-1}$ there. A separation estimate cannot be applied at coincidence. The equality also covers repeated slots. The independent earlier checker tests the two deletion passes numerically (row 12). Here `Deletion.literal_charged_trace` and `Deletion.common_chirality` prove the ordered identities with the source deletion rules and CAR signs explicit.

Sum over ordered stencil weights, integrate, then divide once by the common original vacuum. Write $G$ for the raw pair matrix and $Z$ for this accumulated cross matrix. With $u=h^{-2}$ in **the normalization of (7)** the ordinary covariance is
$$
                 \mathrm{cov}(Y(1),BB)=4uG+2u Z.
$$
In this formula and below $BB$ refers to the two mass insertions, not the kernel matrix. There is no factorization of a link average. The self subtraction is essential. Rewriting with the subtracted pair $G-S$ restores $4uS$. The coefficient $4u$ belongs to the raw equation only.

### A varying trace profile

At fixed sites $y,z$ of the two mass pairs let $g_s$ be the trace profile on the site of slot $s$. Replacing $C_{si}$ by $g_s C_{si}$ in the insertion **and its self bracket** changes the hit at $a$ on the triple of remaining letters $b,c,d$ to
$$
 g_a\big(F_{abcd}-\mathrm{front}(a,b,c,d)\big)
 -\underbrace{\sum_s D_{as}(g_s-g_a)F_{sbcd}}_{\mathcal E(a;b,c,d)}.
$$
Here $\mathrm{front}$ is the right side of the three-letter deletion formula. This follows by applying $1-D$ to the weighted first slot and subtracting the weight times the unweighted result. Define $\mathcal E_4$ by summing $\mathcal E$ over the four choices of first letter with signs $+,-,+,-$, preserving survivor order. Since $g_a=g_b=g(y)$ and $g_c=g_d=g(z)$, the exact result is
$$
 h^2\langle Y(g)X_aX_bX_cX_d\rangle
   =(g(y)+g(z))(2F_{abcd}+Z_{abcd})-\mathcal E_4 .
$$
This is `Deletion.profiled_trace`. In particular the mixed probe of section 5 vanishes at both mass sites for each fixed $y,z$. Its **raw kinetic** contribution is precisely $-h^{-2}\mathcal E_4$, with $g_s$ given by the joint test at $s,y,z$. There is no separate direct or cross term left for that probe. A constant trace profile kills the commutator. Equal bare chiralities alone do not justify dropping it for variable profiles. Nothing here identifies this raw kinetic reading with the entire completed null contact.

## 3. Recover the actual local coefficients at a finite matched endpoint

Use the common microscopic product on physical polynomial labels. Work in the charge-projected channel of a neutral trace and two charged masses, with all ordered label copies retained. The weights in Products (2) for trace plus one, two, three masses are $3,2,1$. The lowest field has weight three. Thus the first contact has only a two-component charged output with no profile derivatives. The second has only a scalar through total order two. The third has no allowed term by charge. The same reasoning gives only a scalar for a mass pair. These are statements about the projected exponent. In a two-mass expectation any neutral field from a one-hit term would anyway pair to zero with the remaining charged mass. Use rows 16, 18, 22–26. For the common product use the entire translated subtraction in the exponent from Translations (5). Offsetting the whole exponential before averaging would not give this prescription.

Let $L$ have the output in its row and the input in its column, with the sign of the **added** trace-mass field. Let $S(f,h)$ and $K(g,f,h)$ be the pair and trace-pair scalars with **subtraction** sign. All are matrices in the ordered mass basis. Let $R=\omega(\theta(g)B(f)B(h))$ be the ordinary product using the actual trace singleton, $m=\omega(\theta(g))$, $G=G(f,h)$, $G_1=G(gf,h)$, $G_2=G(f,gh)$. Taking the three-source coefficient of the exponential, then subtracting the trace mean times the corrected pair, gives
$$
 T=R-mS+L^{\mathsf T}G_1+G_2L-K,\qquad
 T_c=T-m(G-S)=R-mG+L^{\mathsf T}G_1+G_2L-K.                 \tag{1}
$$
These are linear ordered coordinates, hence transpose. Reflection is put into the test basis once. For three charged spectators a one-hit field multiplies the **corrected** remaining pair. The three products of disjoint counterterms, including their negative signs, occur in `four_regroup`. At the operator level the pair scalars and two-hit terms must be retained even when a charged vacuum expectation vanishes.

Choose the fixed disjoint reflected test from Matching section 3. Its reflected matrix has strictly positive Hermitian part at all sufficiently large selected periods and then sufficiently large depths. This property restricts to the charged doublet. `gram_unit` proves invertibility by ruling out a kernel. The reflection maps the charged subspace to itself invertibly. Using its images as the first basis changes the ordinary pair matrix by an invertible row map. Thus the ordinary matrix $H$ for these profiles is invertible as well. This uses neither positivity on an arbitrary test nor a choice of a new state.

Choose a compact smooth plateau $g$ zero near the first mass support and one near the second. Disjointness of the two masses kills both scalar blocks, while $G_1=0,G_2=H$. With both ordinary and completed measurements of the trace in this same test,
$$
             L=H^{-1}(T-R),\qquad
 L_1-L_2=H^{-1}\{(T_1-T_2)-(R_1-R_2)\}.                   \tag{2}
$$
The second identity uses the exactly matched mass basis and each scheme's own trace. The opposite plateau measures $L^{\mathsf T}$ by right inversion. This requires actual mixed trace data. The singleton Gram alone cannot determine the numerator. On the common path one can cross-check (2) with the signed sum $-\sum_{s=r}^{N-1}B_s^{-1}z_s$, where $B_s$ is the full homogeneous mass column at that step, $z_s$ the pair reading of Products (4), and $r$ the first level with $J_s\ge5$. `signed_readings` proves the telescoping with the anchor indexed by zero. No old high-block truncation is required for (2).

At arbitrary overlap, (1) now solves for $K=R-mG+L^{\mathsf T}G_1+G_2L-T_c$. To recover individual scalar coefficients, project on simultaneous proper signed permutations. An odd jet changes sign under inversion. A second-order off-axis component changes sign under flipping one of those axes and a third unused axis. Permutations identify the four surviving diagonal directions. Thus at a fixed site the scalar has seven coordinates multiplying
$$
 gfh,\quad (\Delta g)fh,\quad g(\Delta f)h,\quad gf\Delta h,\quad
 (\nabla g\cdot\nabla f)h,\quad(\nabla g\cdot\nabla h)f,\quad
 g(\nabla f\cdot\nabla h).
$$
Projection can be applied to the recovered scalar functional itself. This does not require a literal parity eigenline for the common mass map. Use germs $1,t,t^2/2$ in one physical coordinate centered at that site, times a bump equal to one nearby and supported inside half a spacing. Take all constants, a single quadratic in each position, and two linears in each pair. This gives the seven coordinate vectors exactly (`Diagonal.recover_all`). With $g=1$ four coordinates remain. These finite-cutoff tests depend on the spacing. No uniform bound on their smooth norms or integration by parts in the finite site sum is used.

## 4. Fixed-reference response and the necessary remainder

Fix the two reference columns at the base point $r=\delta^0$. On a nearby path with the same bare spacing, period, bare action family and unweighted stencil basis, let $C(t)$ be the map to these bare coefficients, restricted to the charged doublet. This is Matching (1), including $h_N^{-2}$ and the ordered inverse columns, with the base reference vectors held fixed. In this section $C(t)$ is unrelated to the charge matrix. Write
$$
 P(t)=C(r)^{-1}C(t),\quad W(t)=\omega_t(B_r(f)B_r(h)),\quad
 \mathcal G(t)=P(t)^{\mathsf T}W(t)P(t)-S(t).
$$
Here $S(t)$ is the actual translated pair subtraction for those fixed reference inputs. In particular $G=W(r)$. If $H$ is an invertible frozen disjoint calibration at an endpoint, its frozen-first, varying-second mixed reading is $HP$. Invert $H$ to recover $P$. Restoring $S$ and conjugating by $P^{-\mathsf T},P^{-1}$ gives $W$ exactly at that endpoint (`endpoint_compensation`). Differences of compensated endpoints need no differentiation of the common fit.

When these paths have entrywise real derivatives, put $D_*=C(r)^{-1}\dot C(r)$, $J=\dot S(r)$. The fixed-reference derivative differs from the frozen-bare derivative by
$$
       D_*^{\mathsf T}G+G D_* - J.                           \tag{3}
$$
The two terms are the literal $B'(f)B(h)$ and $B(f)B'(h)$. The formula requires no commutation with the chiral exchange. A scalar rescaling $D_*=b'I/b$ gives $2(b'/b)G$ for their sum. The conditional differentiability in (3) is extra. Products at a fixed fit do not themselves supply it.

Use Trace action (10)–(11) at $g=1$, with its $x=x_N,y=y_N$. The ordinary derivative has no product subtractions. Apply that operator equality to the two frozen bare insertions, which may overlap. Let $R,m$ refer to the common trace at the base point. Put $E=\mathrm{cov}(\theta_1-\theta_2,BB)$ and $Q=\mathrm{cov}(\mathsf Q_N,BB)$, in the same ordinary integral. For the choice $\theta_2=c_N(\theta_1)$, Older fields (7)–(9) makes $E$ the covariance of the raw null row plus its centered error. Then
$$
 \dot W(r)=x(R-mG+E)+y(4uG+2uZ)+Q.
$$
This uses the action decomposition before the disjoint-support estimates in Lemma 5. Neither $E$ nor $Q$ is discarded at overlap. Inserting (1) and (3), and writing $A=D_*-xL+2yuI$, gives
$$
 \boxed{\displaystyle
 \dot{\mathcal G}(r)=xT_c+xE+Q+2yuZ+
          A^{\mathsf T}\mathcal G(r)+\mathcal G(r)A+
          \underbrace{xK-J+A^{\mathsf T}S+SA}_{\text{diagonal correction}} .}    \tag{4}
$$
Thus the correction can be omitted exactly when $J=xK+A^{\mathsf T}S+SA$. Even $J=xK$ is insufficient in general, as the algebraic witness $A=I,\ S\ne0$ gives $2S$. This witness tests the formula only. It is not a claim that these values occur in the interacting fit. For scalar-channel tests at every fixed grid site, apply `Diagonal.omission_iff` entrywise with the effective derivative ledger $J-A^{\mathsf T}S-SA$. It gives precisely four coefficient checks per ordered entry in the constant-profile case. If the two mass supports are disjoint, $S,K,J$ vanish and one cannot test any of those checks there. The cross term for general opposite chiralities still requires the physical kernel estimate even on separated supports.

## 5. The completed null trace in the common functional

Fix literal representatives whose combination $V$ in section 1 is a neutral scalar null vector of weight at most four in the common functional. Apply Null operators (5)–(6), with the *completed* products and the mean removed (row 8). This step uses its original hypotheses and order of limits. In the charge and signed-permutation projection, for two ordered mass inputs the centered response to a smooth compact joint test $p(x,y,z)$ has form
$$
 \mathcal R(p)=L_c^{\mathsf T}G_1(p)+G_2(p)L_c+
 I_0(p)C_0+I_1(p)C_1+I_2(p)C_2+I_{12}(p)C_{12}.            \tag{5}
$$
Here $G_1,G_2$ are the completed mass-pair readings on the partial restrictions $y=x,z=x$, respectively. $I$ integrates over $x$ the values of $1,\Delta_v,\Delta_w,\partial_v\cdot\partial_w$ acting on the test at $v=y-x=w=z-x=0$, with $x$ held fixed. This basis follows from the same charge, weight and signed-permutation argument as above, now in the relative coordinates of the theorem. The scalar signs in (5) are **additive**. These coefficients include the completed lower contacts. They need not coincide with limits of individual bare terms in (1).

One plateau as in (2) gives $H L_c$ for the centered null insertion, directly, since there is no ordinary three-point term on the right of (5). Invert the same limiting disjoint Gram. For the remaining four joint tests take
$$
 p=\rho(x)\eta(y)\eta(z)\,q(v,w),\qquad
 q\in\{1,\ v_1^2/2,\ w_1^2/2,\ v_1 w_1\}.
$$
Choose $\rho$ smooth compact of integral one and $\eta=1$ near its support, also smooth compact. The integrated jets are the four standard vectors. Subtract the two known partial readings for $q=1$, only the second for $v_1^2/2$, only the first for $w_1^2/2$. For $v_1w_1$ both restrictions vanish identically. Hence
$$
        C_{12}=\mathcal R\big(\rho(x)\eta(y)\eta(z)(y_1-x_1)(z_1-x_1)\big).
$$
`recover_completed` and `determine_completed` prove reconstruction and uniqueness for these five matrix readings with the indicated two-point data. The data are vacuum readings of the fixed completed source, not five independently assumed contact tensors. The same coefficients then act beside separated spectators by the spectator independence in Null operators (5). For a third charged mass, the two-hit **number** still multiplies the remaining label, and the full charged three-hit local term has weight at most one and vanishes.

There is a direct finite-cutoff expression for the last probe. Each factorization of this polynomial test can be taken on the original physical profiles. Its two partial restrictions vanish exactly, annihilating both one-hit terms in (1). Write the seven finite subtraction coefficients in section 3 as $k_0,k_g,k_f,k_h,k_{gf},k_{gh},k_{fh}$, including site weights. At a site in the support of $\rho$, the mixed probe has $\Delta_x p=2\rho$, the two mixed contractions with $x$ equal to $-\rho$, and the remaining mixed contraction equal to $+\rho$. All others vanish. Thus the finite centered triple is the ordinary covariance on that test minus
$$
               \sum_o \rho(a_No)\,[2k_g-k_{gf}-k_{gh}+k_{fh}]_o.
$$
`Diagonal.relative_mixed_exact` checks the four tensor terms. Only the first-axis derivative of $\rho$ enters the mixed contractions, and its full Laplacian is retained before cancellation. For a convergent selected family of null representatives as in FE and Null operators, the **combination** tends to $C_{12}$, taking the cutoff first and the period second. There is no asserted separate convergence of the summands. This probe has fixed physical size, independent of the single-site tests of section 3.

## Scope and verification

The finite result extends the direct calculation in Trace action to overlapping supports. It supplies a mixed-reading method for the signed scheme difference and an exact obstruction to dropping the diagonal correction in the fixed-reference Ward formula. It leaves the actual common lift of the two top components, the interacting mixed readings, possible differentiation of the common fitted path, and the coincident null and error covariances to be supplied. It does not identify the old and common local schemes, replace the physical OPE energy remainder, or change the U13 assessment. Scope anchors are in rows 2–8 of `SOURCES.tsv`. The prior working notes are provenance only.

The formal entry points are `XuGap.Sprint42.Deletion.literal_charged_trace`, `XuGap.Sprint42.Deletion.profiled_trace`, `XuGap.Sprint42.corrected_ward` and `XuGap.Sprint42.recover_completed`. The kernel proof starts with the alternating four-letter word and the one-deletion identity. The Ward proof starts with the ordinary action derivative, including the cross sum. The reconstruction proof starts with the projected finite-dimensional form of (5). The identifications with the published inputs and the source expansions are given above in English.

See the [five-measurement calculation](../Trace/README.md) for the choice of representative and the remaining contacts.
