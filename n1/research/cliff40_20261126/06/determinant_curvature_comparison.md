# Cliff40-06: the complete determinant Hessian needs gauge-jet control

Task `cliff40-06`, [Issue 140](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/140), parent Issue 117; Wilson–Majorana route, frozen C16. Human operator: Li Botao. Author: ChatGPT, GPT-6 Astra Pro, `determinant_curvature` agent. Input main: `8a3955f7e378c1e7779e4e9123f4a83a8ce63e84`. Date: 25 November 2026, America/Los_Angeles.

**Proved here:** an exact obstruction on the actual centered bare Wilson fluctuation operator; the full determinant vacuum/ordered-Hessian comparison, including a volume-independent marked-kernel estimate; and its precise conditional coupling-reset invoice. **Not proved:** the needed marked-jet prices for the interacting output, the free blocked lattice shell remainder, or a repeated physical renormalization step. Issue 140 therefore remains open.

## 1. Input and normalization

Use the source's twelve spin/color coordinates at each site, its charge matrix $C$, and the centered shortest-path block $Q$. The physical fluctuation operator at a ratio-three step is

\[
M_k(U)=D_k(U)+Q_k(U)^{\mathsf T}Q_k(U).
\tag{1}
\]

The physical retained operator is $3-3Q_kM_k^{-1}Q_k^{\mathsf T}$, not the unrescaled recovery kernel's operator. No change of variable or source normalization is made in this packet. The source of (1) and the normalization is [W2, sections 2 and 5](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/72cd7b4a952082f23555239bfa7ea9eef3b4bca4/n1/research/october_route_20261125/w2_fermion_block/uniform_block/gap_decay_and_calendar.md).

The determinant part of the **effective action**, with the field-independent blocking normalization retained separately, is

\[
-\log\frac{\operatorname{Pf}(CM_k(U))}
                  {\operatorname{Pf}(3C_{k-1})}
=-\frac12\operatorname{Tr}\operatorname{Log}M_k(U)
 -\log\frac{\operatorname{Pf}(C_k)}{\operatorname{Pf}(3C_{k-1})}.
\tag{2}
\]

The retained kernel is normalized by $\operatorname{Pf}(3C_{k-1})^{-1}$ and has exponent $-3(\chi-Q_k\psi/\sqrt3)^{\mathsf T}C(\chi-Q_k\psi/\sqrt3)/2$; its fine stabilizer is therefore exactly $Q_k^{\mathsf T}Q_k$. The coefficient three in the retained kernel must not be identified with the coefficient one of this stabilizer. The last term has no gauge derivatives. In comparisons below it cancels because the operator and reference use the same finite space and physical kernel. Reality and the oriented Pfaffian branch are those of W2: $CM_k$ is skew, the quaternionic real structure holds, and the interpolation remains in the connected invertible class. Accretivity is a sufficient branch condition. Bounds below concern the entire trace; no spinor or color sector is omitted.

The source color norm is $-\operatorname{Re}\operatorname{tr}_{\mathbf2}(A^2)=2|A|^2$. Its plaquette price is $1-\operatorname{Re}\operatorname{tr}_{\mathbf2}(U_p)/2$. The physical canonical action is $S_W=2\sum_p(2-\operatorname{tr}_{\mathbf2}U_p)=4\sum_p\mathrm{price}(U_p)$, so $e^{-S_W/g_a^2}=e^{-\beta\sum_p\mathrm{price}(U_p)}$. Thus the Wilson action has coefficient \(\beta=4/g_a^2\), and its Hessian at the identity in a real infinitesimal link field $A$ is

\[
\beta\sum_p |(\operatorname{curl}A)_p|^2.
\tag{3}
\]

Here $(\operatorname{curl}A)_p$ means the oriented sum of the four link increments around the plaquette, the first derivative of its holonomy. This notation describes the full Lie-algebra-valued curvature.

## 2. A compact, local, symmetry-preserving obstruction

This section is unconditional at the stated bare level. Fix the actual centered operator

\[
M_k(U)=D_W(0;U)+Q(U)^{\mathsf T}Q(U)
\tag{4}
\]

on a thermal four-torus with all periods divisible by three and greater than two. W2 proves, for every compact field,

\[
\operatorname{Re}M_k(U)\ge\frac1{54}I,
\qquad \|M_k(U)\|_{\mathrm{op}}\le9.
\tag{5}
\]

At a site $x$, exactly 24 plaquette incidences have $x$ as a corner: six unoriented coordinate planes and four corner positions. For a positive integer $n$ and \(\epsilon>0\), add the following local scalar multiplication operator, with the identity acting on all twelve spin/color entries:

\[
\begin{split}
\big[M_k^{(n)}(U)-M_k(U)\big]_{xy}
={}&\delta_{xy}\frac{\epsilon}{24}
 \sum_{p:\,x\text{ is a corner of }p}
 \left(1-\frac12\operatorname{Re}\operatorname{tr}_{\mathbf2}U_p^n\right)I_{12}.
\end{split}
\tag{6}
\]

The trace in (6) is independent of the chosen plaquette corner and orientation. This follows from conjugacy of based holonomies and $\operatorname{tr}U^{-n}=\operatorname{tr}U^n$ for $SU(2)$. Consequently (6) is gauge covariant and equivariant under the full geometric group whenever the reference is; it preserves the actual centered thermal group of (4). It preserves charge compatibility, the quaternionic structure and $\gamma_5$-Hermiticity. The local support is the same union of neighboring plaquettes for every $n$. Repetition of the loop does not enlarge that support.

Since each price belongs to $[0,2]$,

\[
0\le M_k^{(n)}(U)-M_k(U)\le2\epsilon I,
\quad \|M_k^{(n)}-M_k\|_{\mathrm{op}}\le2\epsilon,
\quad \operatorname{Re}M_k^{(n)}\ge\frac1{54}I.
\tag{7}
\]

These constants do not depend on $n$, volume, seam position or the gauge field. The added term is diagonal, so conjugation by any spatial exponential weight leaves it unchanged. The reference's gap-based spatial decay proof therefore continues to give $n$-independent decay constants.

At the identity the difference and its first gauge derivative vanish. The exact second derivative is

\[
\partial_A^2\big[M_k^{(n)}-M_k\big]_{xy}\big|_{U=1}
=\delta_{xy}\frac{\epsilon n^2}{24}
 \sum_{p:\,x\in p}|(\operatorname{curl}A)_p|^2 I_{12}.
\tag{8}
\]

For completeness, if a plaquette path $U_p(t)$ satisfies $U_p(0)=I$ and $\dot U_p(0)=X$, the trace of its first derivative is zero, $\operatorname{Re}\operatorname{tr}X^2=-2|X|^2$, and differentiating the product of $n$ copies gives

\[
\left.\frac{d^2}{dt^2}
 \left(1-\frac12\operatorname{Re}\operatorname{tr}U_p(t)^n\right)
 \right|_{t=0}=n^2|X|^2.
\tag{9}
\]

Equation (9) also follows from $\tfrac12\operatorname{tr}e^{tX}=\cos(t|X|)$. The additional acceleration of a general group path has the same trace fixed by unitarity, so the result does not assume a special plaquette path.

Write $G=M_k(1)^{-1}$ for the complete inverse. The matrix identity

\[
\operatorname{Re}G=G^\dagger(\operatorname{Re}M_k(1))G
\ge\frac1{54}\,G^\dagger G
\ge\frac1{4374}I
\tag{10}
\]

uses (5) and $G^\dagger G\ge\|M_k(1)\|_{\mathrm{op}}^{-2}I$. Apply the exact Hessian formula of section 3. Every bubble term cancels between the two operators because their zeroth and first jets coincide. Hence

\[
\begin{split}
&\left.\partial_A^2
 \log\frac{\operatorname{Pf}(CM_k^{(n)}(U))}
                {\operatorname{Pf}(CM_k(U))}\right|_{U=1}\\
&\qquad=\frac12\operatorname{Tr}
 \left[G\,\partial_A^2(M_k^{(n)}-M_k)\right]_{U=1}\\
&\qquad\ge\frac{\epsilon n^2}{4374}
          \sum_p |(\operatorname{curl}A)_p|^2.
\end{split}
\tag{11}
\]

The factor is exact: the spin/color trace contributes 12, the Majorana logarithm contributes $1/2$, and every plaquette is counted at four corners, giving $(12/2)(4/24)=1$. The trace is real by the preserved reality class; equivalently take its real part when using (10).

Thus an arbitrarily small uniform operator perturbation, with an unchanged all-compact gap, complete field content, local gauge dependence and spatial inverse decay, can have arbitrarily large curvature Hessian. This is a counterexample to that **supplier implication**, not a claim that (6) is produced by the physical renormalization flow. A bound on actual gauge derivatives is indispensable.

A transparent exact control uses the full twelve-coordinate reference $M_k=rI$, $r>0$, with the same perturbation (6). Its determinant contribution to the coupling coefficient is exactly

\[
\Delta\beta_{\mathrm{det}}=-\frac{\epsilon n^2}{r}.
\tag{12}
\]

This control verifies the normalization and sign in (11); (11), unlike this control, concerns the actual bare centered Wilson operator.

## 3. Full ordered-Hessian comparison

Fix one scale and the same field domain, finite space and kernel. Denote the admitted reference by $M_k^{\mathrm{ref}}$, and write the full difference as $M_k-M_k^{\mathrm{ref}}$. In this section $A,B$ are arbitrary real gauge directions and $\partial_B\partial_A$ is the source's ordered left derivative. Let

\[
G=M_k^{-1},\qquad G_0=(M_k^{\mathrm{ref}})^{-1}.
\]

No commutativity of the operators or their derivatives is assumed. Direct differentiation of the logarithmic determinant gives

\[
\begin{split}
\partial_A\left(-\frac12\operatorname{Tr}\operatorname{Log}M_k\right)
 &=-\frac12\operatorname{Tr}(G\,\partial_AM_k),\\
\partial_B\partial_A\left(-\frac12\operatorname{Tr}\operatorname{Log}M_k\right)
 &=-\frac12\operatorname{Tr}
 \left[G\,\partial_B\partial_AM_k
       -G(\partial_BM_k)G(\partial_AM_k)\right].
\end{split}
\tag{13}
\]

The first term of the second line is essential. At a nonflat base field, exchanging the ordered directions also changes that term; it must not be symmetrized without accounting for the Lie bracket. Formula (13) follows from $\partial_BG=-G(\partial_BM_k)G$ and is valid on the chosen nonzero Pfaffian branch.

Assume a submultiplicative operator-kernel norm. Let $g_0$ bound $G_0$, let $e_0$ bound the full zeroth-jet difference, and suppose $q=g_0e_0<1$. Define the numerical upper bounds

\[
g=\frac{g_0}{1-q},\qquad
\Delta g=\frac{g_0^2e_0}{1-q}.
\tag{14}
\]

The convergent inverse series proves $\|G\|\le g$, $\|G-G_0\|\le\Delta g$, uniformly along $M_k^{\mathrm{ref}}+t(M_k-M_k^{\mathrm{ref}})$, $0\le t\le1$. If $u_1,u_2$ bound the complete reference first and second gauge jets and $e_1,e_2$ bound the corresponding **differences**, the resulting bound is

\[
\begin{split}
\mathcal R_2={}&\Delta g\,u_2+g\,e_2
 +\Delta g\,(g_0+g)u_1^2
 +g^2(2u_1e_1+e_1^2).
\end{split}
\tag{15}
\]

The symbol $\mathcal R_2$ means precisely the displayed numerical invoice; it is not an assumed renormalization remainder. For independently bounded directions, replace $u_1^2$ by $u_Au_B$ and $2u_1e_1+e_1^2$ by $e_Bu_A+u_Be_A+e_Be_A$.

Here is the complete telescoping that proves (15). The linear-in-second-jet term has difference

\[
(G-G_0)\partial_B\partial_AM_k^{\mathrm{ref}}
 +G\,\partial_B\partial_A(M_k-M_k^{\mathrm{ref}}).
\tag{16}
\]

The two-first-jet term has difference equal to the sum of exactly five products:

\[
\begin{split}
&(G-G_0)(\partial_BM_k^{\mathrm{ref}})G_0(\partial_AM_k^{\mathrm{ref}})\\
&+G(\partial_BM_k^{\mathrm{ref}})(G-G_0)(\partial_AM_k^{\mathrm{ref}})\\
&+G\partial_B(M_k-M_k^{\mathrm{ref}})G(\partial_AM_k^{\mathrm{ref}})\\
&+G(\partial_BM_k^{\mathrm{ref}})G\partial_A(M_k-M_k^{\mathrm{ref}})\\
&+G\partial_B(M_k-M_k^{\mathrm{ref}})G\partial_A(M_k-M_k^{\mathrm{ref}}).
\end{split}
\tag{17}
\]

All terms have been retained, including the product of the two derivative errors. On $12V$ coordinates, an ordinary operator norm version gives an action Hessian difference per volume at most $6\mathcal R_2$. Section 4 supplies the stronger spatial-moment version needed for a curvature coefficient.

The vacuum difference is controlled by the same interpolation:

\[
\frac1V\left|\frac12\operatorname{Tr}\operatorname{Log}M_k
 -\frac12\operatorname{Tr}\operatorname{Log}M_k^{\mathrm{ref}}\right|
\le6\int_0^1\frac{q}{1-tq}\,dt
=-6\log(1-q).
\tag{18}
\]

This is a bound on an extensive scalar divided by volume. It does not assert global closeness of the determinant ratio to one.

## 4. A marked-kernel norm and the complete momentum tensor

Ordinary inverse/operator bounds do not control division by external momentum squared. The following explicitly stronger supplier is sufficient.

For a site-to-site kernel carrying an ordered list of zero, one or two gauge-link derivative labels, use the Euclidean operator norm on its entire $12\times12$ spin/color block. Sum those norms over the other endpoint and **all** derivative links and orthonormal color directions, with weight $e^{\alpha\tau}$. Here $\alpha>0$ and $\tau$ is the minimum number of lattice edges in a connected tree containing the two kernel endpoints and both endpoints of every marked link. Take the maximum of the supremum over initial endpoint and the supremum over terminal endpoint. This is the norm used for $g_0,e_0,u_1,u_2,e_1,e_2$ in (14)–(15).

Use the covering lattice, or a specified absolutely convergent lifted-kernel decomposition on a torus. The latter must retain winding terms and their thermal signs. A short distance on the quotient torus alone is not an estimate for the lifted moments. Supplying such a decomposition for an interacting generated operator is part of the input, not a conclusion of this theorem.

**Product estimate.** For a product through an intermediate site, the two supporting trees share that site. Their union is connected, so its tree length is at most the sum of their lengths. The exponential weights therefore multiply. Successively summing the intermediate site and the disjoint ordered derivative lists gives norm at most the product of the two norms. This argument proves the submultiplicativity used in (14)–(17), with constant one. It also explains why the derivative labels must be included in the input norm.

Allocate the trace in (13) to its diagonal site before summing that site. Denote the resulting complete action Hessian density by $H_x(e,f)$; its sum over $x$ is the actual scalar Hessian. This is an allocation of the trace identity, not a claim that each allocated term is a separately gauge-invariant local action. Use $H_x^{\mathrm{ref}}$ for the reference allocation. Since $|\operatorname{tr}_{12}K|\le12\|K\|_{\mathrm{op}}$, (15) gives

\[
\sup_x\sum_{e,f}e^{\alpha\tau(x,e,f)}
  |H_x(e,f)-H_x^{\mathrm{ref}}(e,f)|
\le6\mathcal R_2.
\tag{19}
\]

The sums include all link and color slots. Neither an external-field restriction nor a count of finite test vectors replaces this estimate.

At a translation-covariant input, define the complete volume-normalized two-link Fourier Hessian by summing $H_x(e,f)$ with the phase $e^{ip\cdot(v-u)}$, where $u,v$ are the lifted initial sites of the two marked links, and dividing by $V$. Fixed link directions and fixed colors label its tensor entries. A cell-periodic input can use this same volume-averaged response; it does not thereby acquire the missing unit-translation symmetry. Absolute convergence from (19) permits termwise differentiation. Because $|v-u|_1\le\tau(x,e,f)$,

\[
\sup_{r\ge0}r^2e^{-\alpha r}=\frac4{\exp(2)\alpha^2}
\]

proves, for every pair of momentum directions and every pair of external link/color slots,

\[
\left|\partial_{p_\rho}\partial_{p_\sigma}
 (H-H^{\mathrm{ref}})(0)\right|
\le\frac{24}{\exp(2)\alpha^2}\mathcal R_2.
\tag{20}
\]

For the source's axial quadratic coefficient, equal to half of the indicated second momentum derivative, the comparison cost is

\[
|\alpha_{\mathrm{det}}-\alpha_{\mathrm{det}}^{\mathrm{ref}}|
\le\frac{12}{\exp(2)\alpha^2}\mathcal R_2.
\tag{21}
\]

The two appearances of alpha in (21) have distinct source meanings: $\alpha_{\mathrm{det}}$ is a quadratic action coefficient; the unsubscripted $\alpha$ is the positive spatial weight in (19). There is no assertion that all allowed tensor coefficients coincide. Such equality requires the actual symmetry theorem. On thermal lattices the electric and magnetic tensors require separate checking.

When composing with the same pure-gauge stationary lift $U_{\mathrm{cl}}$, the **total** scalar Hessian is pulled back by its first derivative. The term involving the lift's second derivative vanishes because the first derivative of each total gauge-invariant determinant at the identity is a constant-color invariant linear functional on $\mathfrak{su}(2)$, hence zero. This vanishing is not claimed for an individual trace allocation $H_x$.

The density normalization must change as well. Write $V_{\mathrm{fine}}$ and $V_{\mathrm{coarse}}$ for the two site counts; for ratio $L$ in four dimensions,

\[
\frac{V_{\mathrm{fine}}}{V_{\mathrm{coarse}}}=L^4.
\]

For the following bound, measure **all** lifted distances in coarse-lattice units, allowing fine vertices at fractional positions. Use a tree weight $e^{\alpha_{\mathrm{coarse}}\tau_{\mathrm{coarse}}}$ in section 4. A bound originally stated as $e^{\alpha_{\mathrm{fine}}\tau_{\mathrm{fine}}}$ has $\alpha_{\mathrm{coarse}}=L\alpha_{\mathrm{fine}}$, since $\tau_{\mathrm{coarse}}=\tau_{\mathrm{fine}}/L$. Numerical values of $g_0,u_1,u_2,e_0,e_1,e_2$ are those of this same weight.

Assume the stationary lift's first derivative has the following complete row bound: for each fixed fine-link and fine-color output slot, sum the absolute values of its derivative coefficients over every coarse-link direction, position and orthonormal color input slot, weighting each coefficient by the exponential of $\alpha_{\mathrm{coarse}}$ times a connecting-tree length spanning **both endpoints of both marked links**, in the same coarse metric. The supremum of these sums is at most $B$. The tree for each lift coefficient shares the fine marked edge with the old Hessian-support tree, so the union argument gives the required coarse marked support and spends exactly $B^2$. A bare unweighted operator bound on the lift does not imply this assumption. Summing the allocated fine trace density and dividing by the coarse volume then gives the actual coarse coefficient comparison

\[
|\alpha_{\mathrm{det,coarse}}-\alpha_{\mathrm{det,coarse}}^{\mathrm{ref}}|
\le\frac{12}{\exp(2)}
 \frac{V_{\mathrm{fine}}}{V_{\mathrm{coarse}}}
 \frac{B^2}{\alpha_{\mathrm{coarse}}^2}\mathcal R_2.
\tag{22}
\]

In fine metric notation this prefactor is $12L^2B^2/[\exp(2)\alpha_{\mathrm{fine}}^2]$. This is only a conversion of units; the actual scale factors in $B$ and the jet invoices still have to be proved. No power of $L$ is canceled by fiat. A sharper local-root lift estimate could replace this conservative volume factor, but is not assumed here.

The source of the stationary pullback is [note 16, R3.2](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/cfdabc5d342474f46eaf425c24367afaa7c2d2e3/n1/research/october_recovery_20261125/16_determinant_in_rep.md). In (22), the volume ratio, $B$, $\alpha_{\mathrm{coarse}}$ and every entry of (15) must be supplied for the actual varying calendar; they have not been replaced by their bare values.

## 5. Interaction factor, sources and the exact reset invoice

The body multiplier is the entire source expression

\[
\log f_k=\log\frac{\operatorname{Pf}(CM_k)}{\operatorname{Pf}(3C_{k-1})}
 +\log\langle e^{-W_k}\rangle_{M_k}.
\tag{23}
\]

The second term cannot be suppressed. Its exact gauge response can be written without dropping any interaction or source coefficient. Put

\[
\mathcal S_k=\frac12\psi^{\mathsf T}CM_k\psi+W_k.
\]

The brackets with subscript $\mathcal S_k$ mean the full normalized Berezin integral, whenever its body is nonzero; in a finite source algebra the same formula is a coefficientwise identity on the invertible body domain. For every ordered pair of gauge directions,

\[
\partial_B\partial_A\log f_k
=-\langle\partial_B\partial_A\mathcal S_k\rangle_{\mathcal S_k}
 +\langle(\partial_A\mathcal S_k)(\partial_B\mathcal S_k)\rangle_{\mathcal S_k}
 -\langle\partial_A\mathcal S_k\rangle_{\mathcal S_k}
  \langle\partial_B\mathcal S_k\rangle_{\mathcal S_k}.
\tag{24}
\]

Differentiating the numerator and denominator of the finite Berezin integral proves (24) exactly. Both insertions are even, so their product has no exchange sign. The identity applies with every original physical source kept; no positivity of a Berezin expectation is used. Subtracting the Gaussian formula (13), with its logarithm sign reversed, gives the exact interaction contribution to (23). Its marked norm is a separate required input.

The source one-loop normalization is already derived in note 16 R3.3–R3.4; the present packet does not relabel it as a new lattice theorem. In that normalization $C_G=8$, and the complete reference shell coefficients satisfy

\[
\begin{split}
s_G&=\frac{11}{3\pi^2},\\
\Delta\beta_{\mathrm{gauge}}&=-\frac{11}{3\pi^2}\log L,\\
\Delta\beta_{\mathrm{Majorana}}&=+\frac{2}{3\pi^2}\log L,\\
\Delta\beta_{\mathrm{sum}}&=-\frac3{\pi^2}\log L
 =-\frac9{11}s_G\log L.
\end{split}
\tag{25}
\]

These are reference shell coefficients. The required actual free blocked lattice comparison with an $L$-independent remainder is note 16's explicitly open O3.2.

For a calendar step of ratio $L$, suppose the checked pure-gauge remainder is bounded by $D_G$, the actual reference Majorana lattice remainder by $D_F$, the full interaction term (24) contributes at most $\eta_W$ to every required quadratic tensor, and the marked comparison hypotheses above hold. Then, for each quadratic tensor admitted by the actual symmetry,

\[
\left|\Delta\beta+\frac3{\pi^2}\log L\right|
\le D_G+D_F+\eta_W
 +\frac{12}{\exp(2)}\frac{V_{\mathrm{fine}}}{V_{\mathrm{coarse}}}
 \frac{B^2}{\alpha_{\mathrm{coarse}}^2}\mathcal R_2.
\tag{26}
\]

Where distinct thermal tensor coefficients survive, (26) applies to each reference-matched coefficient only; their equality is an additional obligation. The October scalar reset requires a common coefficient and hence cannot be inferred from separate finite bounds.

The explicit sufficient drift invoice is that the right side of (26) is at most the source's $(S.\mathrm{params}(m+1)).\mathrm{drift}$, with this drift divided by $\log L$ at most $J(m+1)^{-2}$. These are the actual `Calendar.Fits.driftSmall` and `History.Transfer` clauses in `YM/RG/History.lean:114,223–227`. For the cubic reset one must additionally substitute the resulting complete coefficient cap into `CubicGate` in `YM/UVNext/COUPLING_RESET/Precision.lean:87–111`. It is a separate inequality, not a consequence of the slope ratio alone.

Equation (26) is a quantitative conditional invoice. It has no hidden asymptotic remainder. No fixed-scale bound has been promoted to an estimate uniform in a varying calendar. The original October `Rep`, its full symmetry/translation requirements, the physical source bounds and the coupled trajectory remain separate obligations.

## 6. Verification and remaining work

`verify_determinant_curvature.py --check` recomputes exact rational controls: full twelve-coordinate Pfaffian Hessians with noncommuting first and mixed second jets; all five products of (17); reference-error upper bounds; three negative controls that fail when the Majorana factor, seagull term, or double-error product is omitted; the plaquette incidence coefficient; and the exact repeated-holonomy $n^2$ curvature response. It uses Python's standard library. Finite controls verify the statements they execute; (5), (10)–(11), (19)–(22) and their uniformity are analytic arguments.

No Lean code or build is supplied. The October files were read unchanged at `yang-mills-group/OpenAI-YM-20261028@3456e5e75cf8d4cd558955a5c7638fba2d68f464`. Their use here is a source-checked interface, not new formal verification.

The next contribution must bound $e_1,e_2$, the lifted spatial moments, the stationary-lift cost and the complete interaction response for the generated $D_k,W_k$, and prove the actual blocked reference shell remainder. The counterexample (6) rules out replacing those jobs with gap and operator-norm bounds. No criterion, regulator, normalization, source family or score is changed.
