# The uniform mass mark in the separated overlap Ward equation

At one finite cutoff the opposite-charge source in **probe-first centered operator order** is $-2Q+R$. The corresponding **probe-first field-order** expression is $2Q_{\rm f}+R_{\rm f}$, where $Q_{\rm f}=Q$ and $R_{\rm f}=-R$. The remote terms reverse sign with the equation. We derive the result twice, first from the physical Berezin polynomial and then by deleting slots of a marked spectator. The second derivation fixes the trace, the remote terms and the relative sign independently of any mass differentiation under the gauge integral.

References in brackets name entries of [SOURCES.tsv](SOURCES.tsv). Public sources are pinned at `efbafbcb5022c49b38caa9f1a00ebfb419678dd5`. Entries prefixed with 01 identify the accompanying `XuGap.Sprint01` sources by content. The deletion calculation, the verification of the smooth link hypotheses below and the test for a physical tangent are analytic arguments in this note.

## 1. Ordering and the actual mass perturbation

Use even side $n\ge2$, periodic gauge links, all four antiperiodic spin seams and the full product Haar measure. Write $\rho$ for the gauge density including every collar, $q=\beta^{-1}=g^2/4$, $r=1-m$, $D_m=mI+rD$, $N=C^{-1}=-C$. Hold the bare coupling, the test rows and any massless fit fixed. Let $J_m(l)$ denote the **undivided** ordered field integral at fixed links, with positive exponent $\lambda^TCD_m\lambda/2$. The signed permutation formula in [Finite, 147–171] gives the left-tag coefficient $(-1)^{k(k-1)/2}J_m(l)$ on a list of length $k$. This sign is used once on the whole list [Cells, 112–116].

Set $L=\langle\Omega_+,\cdot\rangle$, $v=\Psi$, $X=P_+J_{\rm spin}a^\dagger+P_-a$, $Y=X-NX^\dagger$. Here $X$ is centered and $Y$ represents an uncentered slot. The filled reference obeys
$$
 X_j\Omega_+=0,\qquad LX_j^\dagger=0,\qquad
 \{X_i,Y_j-X_j\}=N_{ij}.
$$
Indeed the plus slots already contain all plus particles and the minus slots are empty. These are exactly the two reference tests in [CAR, 50–58]. **Erratum to [Words, 70].** The ket annihilator in that sentence should read $X_i\Omega_+=0$. The adjacent reverse-order **adjoint** basis construction stands. This agrees with [Super, 299–301], [Checker, 140–141] and [Composite, 43–47].

At $m=0$, $J_0(l)=\mathrm i^k L Y_l v$ [Ordered, 46–58]. Thus a pair acquires a minus and a quartet a plus. The same phase applies to centered fields with $X$ in place of $Y$. Moving one odd probe from first to last multiplies either word by $-1$, with no internal reversal of the triple. This separate permutation applies at every mass [01.OrderRegistration]. Super (9) explicitly specifies field order and the opposite relative operator sign for the triple [Super, 256–275]. Composite (4) already prints the operator minus [Composite, 155–178]. The later cubic extraction also uses this convention [Hits, 199–211, Incidence, 303–316]. These equations require no sign correction.

The uniform perturbation takes three forms depending on which variables are held fixed.

* The physical exponent differentiates to $+\lambda^TC(1-D)\lambda/2$. The bare gauge weight has zero mass derivative at fixed $\beta$ [Response, 24–35].
* In the doubled centered **field** representation the insertion is $+\psi^TC\psi/2$. At fixed microscopic source the transformation also changes its dilation and the pair contact [Local, 101–148].
* After stripping the centered external factors the **operator** insertion is $M=-X^TCX/2$. In ordered Weyl pairs this is the sum of the plus pair minus the minus pair [Charged, 16–51]. The physical-source identity [Words, 164–182] reads
  $$
  Z_m(U,\eta)=e^{\eta^TN\eta/2}\Phi(e^{mM}v;\sqrt r\,\eta).
  $$
  Only the centered letters carry $\sqrt r$. Each contracted pair comes from the mass-independent contact exponential.

The formal bridge at zero mass can be checked directly. Let $V_m$ be the field ket and $G=-\frac12\sum_aY_a X(e_a C)$. Differentiating the finite polynomial gives
$$
 \dot V(\mathrm{remove}_z b)
 =\dot V(\mathrm{raw}_{zCD}b)+v(\mathrm{raw}_{zC(1-D)}b),
 \qquad \dot V(\mathrm{volume})=0 .
$$
Here `raw` appends to the exterior test on the right. The commutators $[X(f),G]=-X(f)/2$, $[Y(f),G]=Y(f)/2$ and the centered equation give the same inhomogeneous relation for $Gv$. Its top test vanishes by excess degree. Subtraction and volume descent give $\dot V=Gv$ [Restore, Volume, 01.KetIdentification]. Since $LG=LM$, any centered list $l$ satisfies
$$
 LX_lGv=LX_lMv-\tfrac{|l|}{2}LX_lv.
$$
This proves the required first derivative on the original ordered source even where $Lv=0$. In particular, replacing $G$ everywhere by $M$ would lose the external factors. The complex variable used in `Rows.jetBalance` parametrizes a truncated expression. The formal proof of `Source.originalBalance` uses the real mass and `orderedTangent`.

For a site multiplication profile $tF_0$ the physical operator is $tF_0+\sqrt{I-tF_0}\,D\sqrt{I-tF_0}$. Subtracting its derivative from that of $D(I-tF_0)+tF_0$ gives $[F_0,D]/2$. The uniform direction makes this zero. The $6/25$ entry of `localBoundary` is a matrix illustration. A block-diagonal profile in a mixed eigenbasis need not be a scalar multiplication at physical sites. Moreover $C[F_0,D]$ is symmetric when $F_0^T C=CF_0$ and $D^TC=CD$, so the difference drops out of an isolated Grassmann quadratic form. The matrix distinction still matters for open rows. The local source contacts in (6) of [Local] remain necessary.

## 2. The two contacts and the Haar identity

Take a spectator $w$ and an active slot $i$ with $N_{wi}=0$. Write $B=\mathcal X D$, $A=CB$, so $A^T=-A$ and $NA=B$. Use $E$ in the units $\rho E=2q\,\mathcal X\rho$. Let $Z=Lv$, $P_{ab}=LX_aX_bv$, $H_{abcd}=LX_aX_bX_cX_dv$. Repeated slots $j,k$ are summed in the original order. Set
$$
\begin{aligned}
 F &= EP_{wi}, & Q&=q A_{jk}H_{wijk},\\
 R &= q\big(\operatorname{tr}B\,P_{wi}-2B_{ik}P_{wk}\big),&
 S&=2qB_{wk}P_{ik}, & D_*&=2qB_{wk}N_{ik}Z .
\end{aligned}
$$
A prefix $d$ means evaluation on $Mv$ in place of $v$. It excludes leg factors. The same notation after integration includes $\rho$ and a common mass-independent scalar $b(U)$ exactly once. Assume integrability of the individual weighted rows on $v$ and $Mv$ whenever using their integrals.

In the quartet the single-contact coefficient is
$$
 N_{wi}P_{jk}-N_{wj}P_{ik}+N_{wk}P_{ij}
       +N_{ij}P_{wk}-N_{ik}P_{wj}+N_{jk}P_{wi}.
$$
Contracting with $q A_{jk}$ gives $-S-R$, since $A_{jk}N_{jk}=-\operatorname{tr}B$. The double coefficient $(N_{wi}N_{jk}-N_{wj}N_{ik}+N_{wk}N_{ij})Z$ gives $-D_*$. Neither step factors $H$. Separation alone permits both $S$ and $D_*$.

For a supported differentiable real link curve, differentiating the positive exponent appends two fields on the right. This gives
$$
 \mathcal X J_m(w,i)=\tfrac r2 A_{jk}J_m(w,i,j,k).
$$
This is `linkPair`, also obtained from the linearized exterior equation and its top test [01.PairInsertion, 01.LinkVariation]. If $\mathcal X b=0$, the derivative of $2q\rho b J_m(w,i)$ is
$$
 \mathcal J_m=\rho b\big[EJ_m(w,i)+qr A_{jk}J_m(w,i,j,k)\big].
$$
In value and first derivative at zero this equals
$$
 \rho b\, r[-F+r^2 Q-rR-rS-D_*]_{v\mapsto v+mMv}.
$$
The outer $r$ on the cubic contribution comes from $\mathcal X D_m$. The numbers of live slots in the quartet expansion are $4,2,0$. Let $I_0=\int\mathcal J_0$ and $I_1=\int\partial_m\mathcal J_m|_0$. With integrated symbols the exact identity is
$$
 dF-dQ+dR=(-2Q+R)+(S-dS-dD_*)-I_1-I_0. \tag{1}
$$
In particular the unmarked integral comes with a minus because the common outer factor differentiates to $-1$. The unprojected calculation follows from `orderedTangent`. The packaged `Source.measuredDeficit` already uses the index hypothesis and drops $dD_*$.

### The physical two-end flow at fixed cutoff

For the generator $T_a=-\mathrm i\sigma_a/2$ of [Ward, 34–44], take $v(t)=\exp(tT_a)$. The tangent uses $v(t)U_{x,\nu}$ and $U_{x-\nu,\nu}v(t)$. In left coordinates the latter is $\operatorname{Ad}(U_{x-\nu,\nu})T_a$, whose $b$-component is $(\operatorname{Ad}U^{-1})^{ab}$. The endpoints add. The pinned `colorBasis` is $\mathrm i\sigma_a=-2T_a$ [Finite, 87–93]. The adjoint matrix is unchanged by that common rescaling. A derivative along the unscaled Lean basis would multiply **both** $B$ and $E$ by $-2$. Use the stated $T_a$ path to match the physical normalization.

The product measure is invariant for each $t$ by left and right Haar invariance [Group, 66–92, 01.HaarTranslation]. For the smooth separated clover test of [AP, 34–52,75–90], $b$ consists of the fixed numerical factors and the probe clover components. Its links miss both moved links. The following verifies the analytic inputs of `Flow` for this choice.

1. The pinned bump is smooth by flat extension at its threshold. Its autocorrelation and the finite density product are smooth [Gauge, 22–61]. On $\operatorname{SU}(2)$ identified with unit quaternions, let $\theta(U)$ be spherical distance from $1$. The chord has square $2-\operatorname{Tr}U=4\sin^2(\theta(U)/2)$. Thus the bump is positive on the open ball of radius $\alpha=2\arcsin(1/480)$. The autocorrelation is positive exactly for $\theta(U)<2\alpha$. Necessity follows by the triangle inequality. Sufficiency follows from the geodesic midpoint, continuity and positive Haar measure of a nonempty open set.
2. Each plaquette has Haar marginal since for $n\ge2$ one of its links occurs exactly once and can be integrated conditionally on all others. The set $\theta=2\alpha$ has Haar measure zero. Indeed normalized spherical volume is invariant under quaternion multiplication and equals Haar by uniqueness, and this level is a two-sphere in the three-sphere. Outside the finite union of these null sets either every plaquette is strictly inside or one is strictly outside. This proves the local nonzero or locally zero alternative almost everywhere. Mere smoothness of a nonnegative weight would not by itself give that alternative.
3. On $\{\rho\ne0\}$, [Gap, 39–63] gives $\|1-H_W^2/256\|\le1023/1024$ for the actual all-axis Wilson kernel $H_W$. Continuity carries this bound to the closure. Choose a neighborhood of that compact set with slack norm bounded by some $s<1$. The binomial coefficients in [Finite, 113–122] are bounded by one. The series and its first link derivatives converge uniformly there by the bounds $s^k$ and $C k s^{k-1}$ on positive powers. This supplies the actual $B$. Differentiating skewness gives $A^T=-A$. Use $E=2q\,\mathcal X\rho/\rho$ only inside $\{\rho\ne0\}$ and extend $E,B$ by zero elsewhere. The weighted force is $2q\,\mathcal X\rho$ everywhere, since the derivative of a smooth nonnegative function vanishes at a zero.
4. The weighted field polynomial extends by zero as a $C^1$ function on the compact product. On the neighborhood in step 3 it is a product of $C^1$ factors, and outside the closed support it is identically zero. Its derivative along the two-end flow is bounded on a compact time interval for each fixed mass. A constant bound is Haar integrable and supplies the local Lipschitz estimate and measurability in [01.FlowBalance, 17–37]. The weighted component reads on $v,Mv$ are bounded and measurable by the finite polynomial formulas, using $\rho E$ for the force. This gives `FiniteReads`, including its marked half, with no bound on the unweighted logarithmic derivative.

Consequently $\int\mathcal J_m=0$ near zero. At fixed cutoff it is a polynomial in $m$ of bounded degree before integration. Finitely many distinct nearby mass slices recover its derivative by polynomial interpolation, so $I_0=I_1=0$. Equivalently, `MassSpan.integralDerivative` uses closedness of a finite-dimensional space of integrable functions of zero integral under pointwise convergence. The Lean proof takes the link data as inputs. It derives both zeros and needs no second mass domination estimate. The argument above supplies those analytic data for a smooth separated physical test on paper. It makes no estimate uniform in cutoff and covers no incident probe with $\mathcal X b\ne0$.

**Separate published correction.** The statement about zero collar Hessian in [Super, 345–351] was corrected in [Breaking, 119–131]. The correction to the reading is $(0,0,2\kappa/\beta)$, small at weak coupling. The force here always differentiates the full density. No Hessian is set to zero.

## 3. Independent derivation from a marked spectator

Use the massless operator identity [Composite, (3)–(4), 107–165]. In its notation the matrix called $B$ there is **$K=BN$ here**. We have $K^T=-K$, $KC=B$, $B^TC=CB$ and $K_{iw}=B_{wk}N_{ik}$. Undo the common integrated vacuum division and write $\langle\,\cdot\,\rangle$ for the $\rho b$-weighted integrated matrix element. Define the odd row
$$
 \mathcal A_i=EX_i-qX_i X^T A X+q\operatorname{tr}(B)X_i-2q(BX)_i.
$$
For an operator spectator $W$ with fixed link coefficients, (4) gives
$$
 \langle\mathcal A_i W\rangle=
 2q\left\langle X_i(BX)_l\partial_l W
       +K_{il}\partial_l W-\tfrac12 X_iK_{lj}\partial_l\partial_j W\right\rangle .
 \tag{2}
$$
This also applies with the common factor $b$ in the spectator because $\mathcal X b=0$. For $W=X_w$ the two sides are $-(F-Q+R)$ and $S+D_*$, respectively. Now take $W=X_wM$. The left Grassmann derivatives are
$$
\begin{aligned}
 \partial_l W &=\delta_{lw}M+X_w(CX)_l,\\
 \partial_l\partial_j W
 &=-\delta_{jw}(CX)_l+\delta_{lw}(CX)_j-X_w C_{jl}.
\end{aligned}
$$
The even mark commutes with each $X$. Put $U_i=2q\langle X_w(BX)_i\rangle$ and $T_i=q\langle\operatorname{tr}(B)X_wX_i\rangle$, so $R=T_i-U_i$. The three terms on the right of (2) give
$$
\begin{aligned}
 2q\langle X_i(BX)_l\partial_l W\rangle &=dS+2Q,\\
 2q\langle K_{il}\partial_l W\rangle &= dD_*+U_i,\\
 -q\langle X_iK_{lj}\partial_l\partial_j W\rangle &=-S-T_i .
\end{aligned}
$$
Indeed the first line moves $X_w$ across two letters and uses $(BX)^T CX=X^TAX$. The second uses $KC=B$. In the third the two Kronecker terms add by skewness, while $K_{lj}C_{jl}=\operatorname{tr}B$ multiplies $X_iX_w=-X_wX_i$. The left side is $-(dF-dQ+dR)$. This proves (1) with vanishing Haar residuals, without invoking the massive equation. It also tests the trace coefficient that the eight-slot example below cannot detect.

For the first equation use [Composite, (1), 43–59] with the same spectators. For any fixed row $g$ put $\kappa_g=(g(1-D)C)_w$. At fixed links $LX_w X(gD)v=\kappa_g Lv$. Deleting in $X_wM$ gives
$$
 2LX_wX(gD)Mv=-2LX_w X(g)v+2\kappa_g(Lv+LMv).
$$
This recovers `markedFirstRow` including the empty mark before selection. A spatial decay interpretation of $\kappa_g$ requires the support of $g$ to be away from $w$. The unrestricted `FirstRow` structure does not impose this distance.

For the selected equation impose $4\mid\nu(U)$ wherever $\rho\ne0$. The particle count [01.ParticleCount, 01.ChargeSelection] gives $\deg(l)=\nu(U)$ on a nonzero centered unmarked word. Each monomial of $M$ adds $\pm2$. Thus $LMv=0$, $dD_*=0$ and the integrated vacuum derivative vanishes. The mask is on the **whole** word including the probe. With a minus probe the marked active part has degree $-1\bmod4$ and the unmarked source has degree $+1\bmod4$. The degree test permits a triple of degree $-3$ in the latter class at index $-4$ without establishing that its amplitude is nonzero. Reverse both chiralities for the other output. [AP, 98–105] discusses the physical index input. The Lean argument requires it explicitly. [Index, 35–42] and [Quarter, 43–58] alone give evenness and a dichotomy.

In the resulting two orientations,
$$
\begin{aligned}
 dF-dQ+dR&=(-2Q+R)+(S-dS),\\
 -dF+dQ-dR&=(2Q-R)-(S-dS).
\end{aligned}
$$
The first line uses RAW operator numbers. The second gives the field orientation expressed in the same numbers. At fixed numerical RAW inputs changing from the literal plus transcription to the correct expression shifts the active row by $-2Q$ and the opposite source by $-4Q$. These statements about a transcription have no implication that the measured $Q$ is nonzero.

## 4. What the fixed input distinguishes

In the test of [01.FixedInput, 23–36] take the two mixed blocks in order $(+,+,-,-)$ apiece, $c=3/5$, $s=4/5$, $w=2$, $i=7$, $E=0$, $q=1$. Use zero-based coordinates and $e_{ab}=E_{ab}-E_{ba}$ for matrix units $E_{ab}$. Then
$$
 N=e_{01}-e_{23}+e_{45}-e_{67},\qquad A=e_{14}+e_{61},\qquad B=NA .
$$
One common centered ket has $Z=c^4$ and pair kernel $P/Z=(s/c)(e_{03}-e_{12}+e_{47}-e_{56})$ [Words, 123–139, 01.MixedCells]. For this product of two even blocks, $P_{21}=108/625$, $P_{27}=0$, $H_{2714}=-P_{21}P_{74}/Z=144/625$ and $H_{2761}=0$. The minus in the third equality is the crossing permutation. Both orientations of the skew edge contribute. Since $B_{71}=1$, $\operatorname{tr} B=0$ and $B_{2k}=0$,
$$
 Q=288/625,\qquad R=-216/625,\qquad (Q-R)/2=252/625.
$$
The last value tests the insertion $+Y^T A Y/2$ beside $X_w X_i$. Its ket-derivative contribution carries the extra minus. The unprojected numerical combination $F-Q+R$ is $-504/625$, the opposite source is $-792/625$, and the literal RAW plus would give $360/625$. Their source difference is $-1152/625$. This tests the contraction formula used in [Checker, 150–163] on another input. That program chooses a plus probe and a minus active slot, while the present example uses two minus slots. Neither the trace term nor either remote term is numerically tested here.

**Exclusion as a real link tangent.** Along any real supported physical curve in a fixed orthonormal chiral basis, [Words, 23–35, Wilson, 23–34] gives
$$
 \Pi=P_-+\Gamma D,\qquad \Gamma B=\dot\Pi=(\dot\Pi)^\dagger .
$$
Equivalently $\Gamma D=(\Gamma+\operatorname{sign}H_W)/2$ is Hermitian. In the displayed example $B_{04}=N_{01}A_{14}=1$ and $B_{40}=0$. Both indices are plus, so this violates Hermiticity even as a principal block. The example falsifies equality of the two numerical RAW prescriptions on the skew CAR test class. It satisfies the checker identity. It cannot serve as a real Wilson-link counterexample, an interacting Haar average or an example of a nonzero change in a fitted mass. The projector derivative check in [Checker, 142–149] precedes a separate draw of the arbitrary skew matrix.

## 5. Consequences for a fixed reading

**Charge and reconstruction.** For a minus probe, let $q_-$ and $q_+$ be the active and opposite projections of the same cubic label in common units. In particular $q_+$ includes any surviving degree $-3$ triple. The five-coordinate map of [Super, 366–399] acts on the active channel. If $E_2^b$ denotes a hypothetical literal-plus RAW row, replace it by $E_2^c=E_2^b-2q_-$. With $W,\mathcal D,k$ fixed, $\Delta=I-\mathcal DW$, marked read $\mathcal M$ and unmarked read $\mathcal U$, the change in the opposite source times $k_2$ minus the marked discrepancy is
$$
 -4k_2\mathcal U(q_+)+2k_2\mathcal M(\Delta q_-).
$$
To apply `residualChange` with its single argument, take the direct sum of the two charge spaces, $q_N=(q_-,q_+)$, extend $W,\mathcal M$ by projection to the active summand, send $\mathcal D$ into that summand and let $\mathcal U$ read the opposite summand. Equivalently apply the two linear identities separately. Identifying the two **projected** labels would be unjustified. This comparison presumes an actual transcription error. A consistent change between field and operator conventions requires no such refit.

If the old third bare coordinate vanished, keeping $k$ produces $x_3=-2k_2(Wq_-)_4$ (zero-based). A new direction proportional to $((WE_2^c)_4,-(WE_1)_4)$ kills that coordinate when the vector is nonzero. Recompute the other coordinates and the profile correction for any new direction [01.Matching, 01.BareProfile]. Nonvanishing of $u_1$ does not follow from the norm of the direction.

**The AP observable.** The physical probe is the origin clover. The all-axis AP reading uses the localized weight and all four forward and backward differences [AP, 20–90]. The thermal slice in [Response, 7–16] shares the algebraic quotient. It is a different observable [AP, 283–292]. On the chosen lift, with the sign of each incoming edge taken at its tail,
$$
 D_\mu^0 f(x)=\tfrac12[\epsilon_\mu(x)f(x+\mu)-\epsilon_\mu(x-\mu)f(x-\mu)] .
$$
Index translation gives $\sum f D_\mu^0 J=-\sum (D_\mu^0 f)J$. Thus for $w=(v_1,v_2,x_1,x_2,x_3)$, $u_j=x_j-v_j$ for $j=1,2$, and marked currents in the same physical units,
$$
\begin{aligned}
 \mathrm{bare}(w)&=u_1d_S+u_2d_T+P_{\rm err}+x_3H_3,\\
 P_{\rm err}&=a^4\sum_{x,\mu}(a\partial_\mu f-D_\mu^0 f)(v_1 S_\mu+v_2 T_\mu).
\end{aligned}
$$
Here $d_J=a^4\sum_{x,\mu} f(ax)D_\mu^0J_\mu(x)$ for $J=S,T$ and $H_3$ the marked third column. The discretization error enters with a minus after solving for the shifted current. The stencil theorem accepts arbitrary samples of $df$. A derivative estimate needs a smooth physical lift.

**The calibrated identity.** Take one branch with $E=k_1E_1+k_2E_2$ and $w=WE$. Restore the same clover, color, spin, profile, bare units and integrated normalization in every read. Write $C_\chi$ for its unmarked chi reading, $L_1$ for the integrated first-row contact, $L_2=S-dS$ for the summed second-row remote contribution and $O=-2Q+R$ for its summed opposite source. Require the three calibrations of [01.FittedReading, 54–67]. Substituting the two marked equations in $\mathcal M(\Delta E)=\mathcal M(E)-\mathrm{bare}(w)$ gives
$$
\begin{aligned}
 u_1(d_S+A_0d_T+2C_\chi)={}&
 2(u_1-k_1)C_\chi+k_1L_1+k_2(O+L_2)-\mathcal M(\Delta E)\\
 &-P_{\rm err}-x_3H_3+(u_1A_0-u_2)d_T .
\end{aligned} \tag{3}
$$
This form survives $u_1=0$. For $u_1\ne0$ let $\mathcal R(A_0)$ denote the right side divided by $u_1$.

**Physical order and quotient.** At separated sites $J_m(i,w)$ has the opposite sign to $J_m(w,i)$. When the slots have equal chirality the unmarked centered pair is zero by the index selection. Its sink-first field derivative is therefore $+LX_wX_iMv$, with no leg loss. The same vanishing of $LMv$ gives $Z_{\rm int}'(0)=0$, and [Partition, 45–62] gives $Z_{\rm int}(0)>0$. All normalized pair derivatives use this one divisor. The two traces contract the sink matrix, the ordered pair and the ordinary transpose of the probe. The pinned spin parities give $c_1(0)=s_2(0)=\tau_2(0)=0$ [01.SpinTrace, 01.TraceRow, 01.TracePacket]. The exact thermal checker uses symbolic traces [RatioTest, 44–60]. The free AP program checks small imaginary parts before taking real parts [APTest, 192–205]. The formal packet takes real parts by definition. Identifying arbitrary complex packet sums with unprojected real physical traces requires a reality argument for the chosen data.

For the real physical clover test, the argument of [Response, 95] survives every real seam. Let $J=J_{\rm spin}$ act on each spin block. The matrices in [Finite, 75–104] give $J^T=J^{-1}$, $\det J=1$ and $\overline{\gamma_\mu}=J^T\gamma_\mu J$. The real adjoint links and seam signs then give $\overline{CD_m}=J^T CD_m J$. Changing variables by $J$ in the conjugated Berezin coefficient preserves the oriented measure. The conjugated two-spin matrix and trace pairing are both conjugated by this same orthogonal matrix, so their trace is unchanged. This argument works on singular strata. It applies to the complete real test and need not make each chiral summand real.

Write $c_i,s_i,\tau_i$ for the normalized readings of the undifferenced clover and the two shifted currents, respectively, using $C$ for $i=1$ and $C\gamma_4$ for $i=2$. With values evaluated at zero, require $c_2\tau_1\ne0$. Put $A_0=-s_1/\tau_1$. Products of readings use separate integrations. Differentiating [Ratio, 11–19] gives
$$
 \mathfrak m'_0=\frac{s'_2\tau_1-s_1\tau'_2}{-c_2\tau_1},
 \qquad
 \mathfrak m'_0-2
 =-\frac{s'_2+A_0\tau'_2+2c_2}{c_2}
 =-\frac{\sum_\sigma \mathcal R_\sigma(A_0)}{c_2}.
$$
The last equality assumes every branch divisor $u_1$ is nonzero and the three complex branch sums equal $c_2,s'_2,\tau'_2$ respectively. It uses a single $A_0$ and no per-chirality mass quotient. With the complete physical defect of [Ward, (17)] and [AP, (3)], the middle expression is $(b'_2\tau_1-b_1\tau'_2)/(c_2\tau_1)$. The minus cubic coefficient in the action defect belongs to the combination $\mathcal E_1-\mathcal E_2-O_1$ [Breaking, 53–89]. It is consistent with the positive field coefficient in $\mathcal E_2$.

The Lean result `TracePacket.shiftedMass` proves the registered finite identity. It leaves the actual clover packet, map construction, calibrations, chiral sums, index input and nonzero factors to the application. Fixed-cutoff nonvanishing on selected parameters does not control inverse denominators uniformly [AP, 294–300]. No smallness of (3), convergence of the interacting slope to two, or uniform normalized RG trajectory follows from this calculation.
