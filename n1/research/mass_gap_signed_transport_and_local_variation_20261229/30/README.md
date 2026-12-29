# An untouched axial bilinear beside a local double hit

Fix the selected period and the observation level. Use the original massless adjoint SU(2) Majorana half-overlap, four antiperiodic spin axes, periodic links, trivial imposed center, the fitted common trajectory and the hypotheses of the cited estimates. All physical labels below start at the microscopic cutoff. Write $a=a_N$, $M=a_0/a$ and $O_*(a^q)$ for a bound $C_\epsilon a^{q-\epsilon}$ for every $\epsilon>0$. All lists are fixed. Keys refer to [SOURCES.tsv](SOURCES.tsv) at public commit `efbafbcb5022c49b38caa9f1a00ebfb419678dd5`.

**Result.** Let $A,B$ be two physical bilinears, $B$ axial. Assign both hits to $A$ and leave the whole centered $B$ in the original occupied coefficient. For two local elementary equation hits, the replacement of their direct coefficient by its prescribed unmarked mean has error $O_*(a)$ in the absolute history norm. For one local elementary equation hit and one raw auxiliary hit, the assigned term itself is $O_*(a^2)$. Neither estimate requires a gap between the two physical supports. The second uses a two-copy estimate proved below, with an immediate specialization to the physical clover columns from Paired (2). The first also gives an empty-auxiliary consequence for the complete two-equation coefficient in §4. Section 6 gives a separate finite-cutoff obstruction to treating an overlapping composite as a spectator in Field Equations (18).

These are estimates for the indicated coefficients. They do not identify all physical contacts on the selected trajectory. The Lean entry point is [Sprint30FieldEquation.lean](../XuGap/Sprint30FieldEquation.lean).

## 1. Common history and prescription

Let $\mathcal I(g)=\mathcal Z^{-1}\int g\,d\mu$ with the original positive link measure and all conditional draws down to the fixed level $t$, and the single original vacuum denominator $\mathcal Z>0$. Keep the entire vector of exterior coefficients in the Hilbert norm before projecting the history. Let $T$ be the unmarked centered vector and $p=\|T\|=\langle\xi,T\rangle$ the complete-line reading [Column 58–86, Squares (1)]. The empty coordinate of $T$ is a different reading. In particular, $d|\rho_t|=p\,d\mu/\mathcal Z$ and $\mathbb E_0$ uses the unmarked empty coordinate. All products below are on the same history. Pointwise norms bound the variation on every measurable image and allow an arbitrary bounded multiplier on the original history after the estimate.

Use the physical field $a\sum_x f(ax)\psi_x^T B_N(v)\psi_x/2$ of Bilinear (1), with $B_N(v)$ skew and the color identity. Each spin coefficient is subpower. Decompose the axial matrix into its finitely many plus-minus entries, using skewness to combine the two orders. Indeed $C$ preserves chirality and $\gamma_\mu$ reverses it. Spin (1) and Matching §1 give charge conservation modulo four, and the four axial matrices span the four opposite-spin skew blocks. The empty reading of each such color sum is zero sitewise [Matching 117–136, Bilinear 60–72]. There is no free scalar subtraction. In operator order this field is the negative of the centered two-letter word [Words (3)]. For one spin block use
$$
 T_B=-\sum_{i=(x,c)} b_x T_{f_i g_i},\qquad
 b_x=a f(ax)(B_N(v))_{+-},
$$
where $f_i,g_i$ are coordinate rows at the same site and color, of opposite chirality. The sign has no effect on its norm. The ordered sites of $A$ and $B$ are summed separately. Tensor profiles suffice here. For smooth joint profiles on fixed boxes, an absolutely summable Fourier expansion into product tests gives the same bound, since all site envelopes below allow bounded deterministic weights. Use a fixed finite partition into lifted boxes for the seam signs.

## 2. The weighted square

The power $O_*(a^{-1})$ in Variation (1) for an untouched axial field is critical against a multiplier of size $a$. To exploit a *weighted* second moment of the multiplier we need the following stronger pointwise form.

Use $w_i=|b_x|$, $F_i=P(f_i)$, $G_i=P(g_i)$ and $H_{ij}=P(f_i,g_j)$ on the original output lines. Let
$$
 J=\sum_{i,j}w_iw_jH_{ij},\qquad
 D=\sum_i w_i\sqrt{F_iG_i},\qquad
 A_B=\operatorname{Re}p_{B\bar B}+2J .
$$
Here $B,\bar B$ in the signed reading use the operator convention of Squares (8), with the partner on both rows of the second word. Its $c=m(B)$ is zero. Squares (5) at **every cross pair** gives
$$
 pH_{ij}=F_iG_j+|p_{f_i g_j}|^2+|p_{f_i g'_j}|^2.
$$
Consequently $D^2\le(\sum w_i F_i)(\sum w_j G_j)\le pJ$. There is no lattice-volume loss in this inequality. By Squares (8)–(9), $A_B\ge0$ and $\|T_B\|\le\sqrt{p A_B}+C D$. Therefore
$$
 \boxed{\ \|T_B\|^2\le p\,E_B,\qquad E_B=2(A_B+C^2J),\qquad
                 \mathcal I(E_B)=O_*(a^{-2}).\ }                 \tag{1}
$$
For the last statement use Variation 305–345. The signed first term is integrated by its count-four estimate after the individual empty-mean subtractions. For the second, sum the three colors in each index and use the two complete pairs with absolute deterministic site profiles. Their singleton scalars vanish by charge. The count-four scalar enters at most once, including coincident sites. In particular the first term has **no absolute value inside its integral**. The complete-line square remains valid for $p=0$ and then $T_B=0$. No pointwise division by a sampled Pfaffian occurs. The Lean proof is `Axial.diagonal_sq`, `Axial.weighted_square` and `axial_energy`.

For any scalar $u$ on this history one obtains
$$
 \mathcal I(|u|\,\|T_B\|)
   \le \sqrt{\mathcal I(|u|^2p)\mathcal I(E_B)}.                  \tag{2}
$$
The finite-constant version in `transfer` and `untouched` uses $2a^3|u|\|T_B\|\le |u|^2p+a^6 E_B$. In particular if $\mathcal I(|u|^2p)\le a^4 v$, $a^2\mathcal I(\operatorname{Re}p_{B\bar B})\le S$ and $a^2\mathcal I(J)\le L$, the bound is $a[v+2(S+(2+C^2)L)]/2$. Integrability of the resulting absolute cost follows by domination.

The variance exponent must beat two for (2) alone to force decay with (1). On two equally weighted histories take $p=1$, $u=\pm a$ and a scalar field with the same signs and magnitudes $a^{-1}$. Both means vanish while the product is identically one [`critical_pair`]. This tests the inequality alone. The physical inputs below beat this threshold.

## 3. Two local equation hits

Use the full combined equation self correction [Contacts (1), LocalPairs 72–79]. Write $K=C^{-1}$, $\Gamma=K^T B_N(v_A)K$. For two distinct odd equation labels, fix spin components $i,j$ of their two rows. At the site $x$ their entries before the overlap are $a^{3/2}X_x$ and $a^{3/2}Y_x$, with the allowed local adjoint columns and bounded deterministic profile factors. The columns include the genuine values at rank loss. Bilinear (7) and Hits (1)–(3) give the coefficient on $A$ in the indicated source order
$$
 R_A=a^4\sum_x f_A(ax)\Gamma_{ij}\,X_x^TY_x,\qquad m_A=\mathbb E_0 R_A. \tag{3}
$$
The reversal in the half form has the minus of the odd swap and the minus of skew transpose. Thus the two orders add, the half cancels, and no conjugation enters the color pairing. The power is $1+3/2+3/2=4$. Only the unhit word has its centered field-order sign. See `Ordered.gamma_skew`, `Ordered.coefficient` and `Ordered.equations`.

The scalar $X_x^TY_x$ is a fixed-stencil gauge singlet even for two different local columns. Use Local §5 on its real and imaginary parts if needed, extracting the numerical spin factors and profile bounds. In the proof of (3) there, lines 474–525, the bound **before weakening** is
$$
 \mathcal I(|R_A-m_A|^2 p)\le C_{t,d} Q^3(a^4+a^{28/5})
                   =O_*(a^4).                                    \tag{4}
$$
The constant can absorb the finite spin sums, with any numerical subpower losses retained in the last expression. In detail the extracted mixed scalar costs $O(Q^3a^4)$, each single stopped increment or mean difference costs $O(Qa^{14/5})$, and the stopped mixed increment costs $O(Q^3a^{28/5})$. Local (5) makes $Q$ subpower. Even the displayed weaker Local (3) would give $O_*(a^{1/4})$ in (2).

Applying (2) to (4) yields
$$
    \boxed{\mathcal I(\|(R_A-m_A)T_B\|)=O_*(a).}                 \tag{5}
$$
The full original complement remains. In the equal unit-frame example $X_x^TY_x=1$ almost everywhere after taking out the scalar weights [Unit 20–40]. The fluctuation then vanishes exactly. The mean can have a nonzero axial limit for a suitable spin entry and profiles by Bilinear (10). This precludes dropping the mean merely because the fluctuation is small. It does not give a positive lower bound on an arbitrary passive marginal [Joint 107–114, 302–320].

## 4. Consequence at zero auxiliary source

Take precisely two physical axial bilinears $A,B$ and two local equation labels, no ordinary label, and select the empty auxiliary component. This paragraph allows overlapping physical supports in the original Products and translation-corrected prescription. Comparison (1) gives weight $4-2=2$ for the two-even-label exponent. Its only possible correction is a number. The two singleton scalars vanish. A number has no slot for a direct hit, and by Contacts (1) there is no remaining equation self form at zero auxiliary and ordinary sources. This accounts for the entire two-label contact correction, even if that number grows.

Thus the two-equation coefficient is the empty projection of
$$
 R_A T_B + R_B T_A + D_{AB},
$$
where $D_{AB}$ is the ordered distinct-hit term. Subtract $m_AT_B+m_BT_A$ on the proper sublists, equivalently extract after $\exp(-\mathsf R_N^{\rm loc})$. Both subtractions use the same equation labels, so their product vanishes. Each single-hit row of $D_{AB}$ is a local ordinary row of size $a^{5/2}$ after removing bounded profiles and numerical spin coefficients. **Local (2)** with two such rows already gives $\mathcal I(\|D_{AB}\|)=O_*(a^{4/5})$. This uses the whole signed row sums, without taking a sum of sitewise norms. No near/far decomposition or new distinct-hit estimate is needed.

By (5) in both orders and `compose`, the subtracted empty coefficient has absolute history cost $O_*(a^{4/5})$. Without any further test, the means multiply zero empty vacuum readings of their complements, so the same order holds for the integrated unsubtracted coefficient in this particular case. With a history test the mean terms stay in place. The empty projection matters for completeness of this enumeration. At positive auxiliary degree equation labels can also go to the output. The estimate (5) itself holds on the entire retained vector.

## 5. A raw hit and a local equation hit on the same field

Keep the independent primed raw copy of Raw (1) until the final exterior assignment. For one fixed output component $k$ of the raw copy and one spin component, put $Y_x=(B_t)_{k,x}$ with its three color entries and actual spin lift. The two contributions of the mixed part of Bilinear (7) agree with their source order restored. With $X$ the local equation column as in §3, their sum on $A$ is
$$
     a e,\qquad e=a^{3/2}\sum_x f_A(ax)\Gamma_{ij}\,X_x^TY_x .
$$
The column and the occupied word use exactly the same links and draws. A wedge estimate on the occupied output alone would miss the independent raw component. For instance, multiplication by a slot already present annihilates an occupied monomial, while a new copy of that slot does not. This distinction is explicit in Raw 157–185 and LocalRead 190–228. We need the scalar estimate
$$
                   \mathcal I(|e|^2 p)=O_*(a^4).                  \tag{6}
$$

**Direct clover case.** For the local column $F/g$ of Moments §2, $e/a$ is a component of the clover incidence of Paired (2), up to fixed spin rotations, numerical subpower factors and bounded deterministic weights. Its site cost is $a^{1/2}/g$. Take just this one external row and no active coordinates. Paired 76–101, 111–161 give $\mathcal I(|e/a|^2 p)=O_*(M^{-2})$ on the entire unmarked output. Since $a_0$ is fixed this proves (6). No extension of the one-row estimate is needed in this case.

**Extension to the fixed-stencil local columns.** We give the additional first-step argument here since Paired states its result for clovers. The inputs are precisely the held-link bound of Stencil §1 and Local §2, the actual column transport estimates of Transport §§2–3, and the unmarked terminal majorant of Paired §4, on their common schedule.

1. Mark the external occurrence and its complex conjugate with separate square-zero tags and two distinct exterior slots. In the conjugate occurrence the real column is the same $B_t$, and the numerical weights are conjugated. No Wick contraction uses a copied slot. Keep the complete-line reading of the unmarked ket as the terminal test. Expansion on the two tags gives exactly $|e|^2 p$ with the fixed permutation sign, including a repeated output index. This is the external construction of Paired 145–192. Each input has one external adjoint slot, even ordinary parity and no ordinary letter. The contracted stencil is invariant because its color rotates with that slot. Every nonempty connected part carries positive external degree, so none can produce an extracted number.

2. At the first step only, use per-anchor costs $O_*(a^{3/2})$ for a single and $O_*(a^3)$ for a connected pair. To verify applicability for a Borel column, put **all** regular non-tree arguments of both local stencils in the held set with the hard protectors of Stencil 77–151. Take their union on an overlap and keep the true joint density. The tree rotations cancel between the local adjoint and its column end. In the link variables the local Borel functions are constant under the six derivatives, including on branches selected by rank. The Jacobian cancels on returning to Gaussian variables and the density score costs moments through degree twelve. Frozen inputs use the value bound. The only change from the ordinary marked calculation is the external linear substitution. Its column has the summable second moment of Transport (4), including every path and decision window. On held arguments apply that same change of variables to all smooth shared factors. Remaining derivatives act on smooth calls on their own branches, retaining the forced tests and their actual events [Transport 192–251, 282–297]. For the two slots use the moment on either path and the zero moment on the other. The external coefficient norm is submultiplicative, with no new occupied send, and all support unions precede the hit count [Transport 253–268, 299–322]. Thus the rescaling proof of Stencil 152–178 applies with the external slot weight one. Enlarging the first-step constant to pay the path, support and derivative costs is allowed by Local 230–251 and Step (3)–(4). Even a missed first-step ratio power is subpower by Step (3). No derivative of the Borel frame, no gap to its conjugate, and no new choice of schedule is used.

3. At later steps let $H=a_s/a$ at the incoming level $s$. Normalize the single and connected-pair per-anchor norms by $a^{3/2}H^{-1/2}$ and $a^3 H^{-1}$, respectively. The first values are subpower by step 2. In a linear step of ratio $L$ the two bounds before children are $C_jL^{-9/2}$ and $C_jL^{-5}$ by Transport (2). In the first bound the external singleton has even ordinary parity, and the absence of an invariant single adjoint at the identity gives the needed improvement [Transport 374–406]. There is one $L^4$ child count per incoming root. The changes of unit are $L^{1/2}$ and $L$, exactly canceling the remaining powers [`transport_units`]. The only nonlinear forcing joins the two singletons. Transport (3) includes children, so its cost in the new units is at most $q$ times the squared normalized single envelope, with $q$ the maximum of the one-step polynomial times $L$ and the fixed multiplicities. It is subpower, charged at one joining only.

4. Write $u_r,v_r$ for the normalized envelopes. Then $u_{r+1}\le c_r u_r$, $v_{r+1}\le c_r v_r+q u_r^2$, $c_r\ge1$. With $K_i=\prod_{r<i}c_r$, the stopped connected and disconnected terms together satisfy
$$
 v_i+u_i^2\le K_i^2[v_0+(i q+1)u_0^2].
$$
Here $i=O(1+\log M)$, and the linear product is subpower by the pre-ratio requirement of Paired 293–309. Extend the sequences by constant values and $c_r=1$ after stopping when using the infinite-index Lean definitions. At level $t$ the remaining anchors, terminal indices, complete-line functional and partition count cost a fixed constant by Paired 365–380. The two powers restored together are $a^3 H_t^{-1}=a^4/a_t$. This proves (6) via `Copies.restore` and `Copies.restore_units`. The key input in this argument is the even-parity one-slot transport estimate. An entrywise column bound without singlet cancellation gives no such conclusion.

Now apply (2) to $e$ and restore the factor $a$ of $A$. For either route to (6) one obtains
$$
            \boxed{\mathcal I(\|a e\,T_B\|)=O_*(a^2).}             \tag{7}
$$
The raw slot is still separate in this norm. Identifying it in the prescribed order is a bounded operation at fixed $t,d$. The external auxiliary half forms independent of these labels are also harmless. Each entry sums over one fine site and two actual columns, hence costs $O_*(a^{5-4})$ by Column (7)–(8), and the exponential is finite. No consumed equation or field can be used again. Equation (7) is the stated mixed assignment, with no assertion on other assignments containing additional unhit fields. The Borel extension above is an analytic argument. Lean checks its discrete propagation and transfer given the one-step and restoration inputs. The direct clover specialization stands separately.

## 6. What may be a spectator in FE (18)?

**A separated product may be. An arbitrary overlapping composite may not.** FE Lemma 2(b) allows a microscopic local product, including its internal coincidences and prescribed scalars, and the specified centered auxiliary observations. FE Theorem 2 requires separation of $W$ from both the equation profile and the position test, with margins for every read. Lines 572–582 expressly exclude measured links and elementary fields from this $W$. The extension by (15b) is after passage to the limit. The newer Gluino Lemma 1 permits gauge tests even at the gluino row because that fixed-link identity varies no links. The physical letters in those tests still undergo deletion. This distinction also explains the read restriction in Map 59–71.

An overlapping local field belongs among the $O_i$. In FE (18a) the coefficient of the selected sublist multiplies the **entire** complementary $T_N(O_{J^c})$. Equation (17) acts on that original product. In (18), the identity is signed, and FE 620–630 do not supply separate convergence of the variation and the local sum. Neither an absolute bound before marginalization nor a right to suppress a deletion follows.

**A literal obstruction.** Use the even weight-four gluino row with multiplier $\mathsf P^c=X^c_\alpha$, no derivatives, and equation spin $\beta$. These sixteen rows are actual basis entries [Gluino 97–106, FE (2), (12)–(13)]. One may take the corresponding finite null vector and rescale the whole row by any required nonzero bounded normalization. Take a genuine axial field with skew matrix $B_N(v)$ and profiles meeting at the origin with nonzero product. Work at identity links on the original four-axis antiperiodic grid, an admitted configuration [AP 31–37, 103–106]. With $k_i=(2l_i+1)\pi/n$ and $w=-1+\sum_i(1-\cos k_i)$, Symbol 78–92 gives
$$
 (1-D)_{oo}=\lambda_n I,\qquad
 \lambda_n=\frac1{n^4}\sum_k\frac12
 \left(1-\frac{w}{\sqrt{w^2+\sum_i\sin^2k_i}}\right)>0 .
$$
Indeed $l_i\mapsto n-1-l_i$ reverses every sine and preserves the denominator. The squared denominator is $1+2\sum_{i<j}(1-\cos k_i)(1-\cos k_j)\ge1$ [Wilson 24–54]. Each scalar summand is nonnegative and the mode with all $l_i=0$ contributes strictly for $n>1$. Lean proves cancellation and positivity for this actual finite grid in `Free.vector_sum_zero` and `Free.diagonal_pos`.

In the first line of FE (16) read the coefficient of $X_\alpha^c(o)X_\delta^c(o)$ with $\alpha\ne\delta$. No other pair of sites contributes. The minus for the odd multiplier and the sign converting the physical bilinear to the centered word cancel. Apart from the nonzero row and profile factor $g$ (including $2ah_N^{-2}$), the coefficient is
$$
  \lambda_n\sum_k K_{\beta k}
           \frac{(B_N)_{k\delta}-(B_N)_{\delta k}}2
       =\lambda_n(K B_N)_{\beta\delta}.
$$
The reverse ordered coefficient is read with the exterior minus. If $\Gamma_{\beta j}\ne0$, skewness of $K$ implies that some such $\delta$ has nonzero row entry, and one can choose $\alpha\ne\delta$. Bilinear (3), (10) supply a fixed nonzero limiting axial entry on the specified further selection at large fixed period, hence a nonzero finite entry eventually. See `FE.variation_survives`. This is a nonzero coefficient of the literal variation **before** applying the occupied functional. It makes no assertion of a lower bound after integration, nor does it preclude cancellation by the other terms prescribed in (18).

For the odd weight-$9/2$ current channel there is a different restriction. With $b\ge1$ weight-three bilinears and otherwise even labels of weight at most four in the contact subset, parity excludes the scalar. Columns 49–68 give $w'\ge7/2$ while FE (18) gives $w'+n'\le9/2-b$. Thus the only possible nonzero local term has $b=1,w'=7/2,n'=0$ [`Ordered.odd_subset`]. This limits the **local subset** only. It leaves the complementary axial insertion and the exact variation intact.

## 7. Scope and provenance

Joint 302–320 and the zero site mean in Matching prevent one from reading the size of the passive axial field from the contact matrices. Hits (7), Passive (1) and Raw (2) treat different signed comparisons with margins. Equations (5) and (7) here concern one specific unhit microscopic axial field before projecting any history.

See the [fixed-link test and the assumptions on the first integration](../Field/README.md).

The remaining questions include two or more untouched axial fields, arbitrary higher composites, the other positive-output assignments, and separate physical Ward, mixing and anomaly limits. Even in this two-field case (5) retains $m_A T_B$ and does not establish its limit for every test. No uniformity in the period or observation level, no unrestricted FE (18) extension and no change to Score are claimed.
