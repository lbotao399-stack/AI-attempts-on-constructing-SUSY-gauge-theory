# U03 · The separated physical contact phase and the shifted Ward deficit

The uniform bare mass derivative gives **$-2Q_{\rm raw}+R_{\rm raw}$** in the probe-first operator convention. Its FIELD form is **$2Q_{\rm field}+R_{\rm field}$**. Here $Q_{\rm field}=Q_{\rm raw}$ while $R_{\rm field}=-R_{\rm raw}$ in the full word with the probe included. The two equations have opposite overall orientation. Copying the FIELD plus sign into the RAW equation at fixed numerical $Q,R$ changes the active row by $2Q$ and its marked source by $4Q$.

The main Lean result is [`TracePacket.shiftedMass`](../XuGap/Sprint01TracePacket.lean), with a general differentiable formulation in [`physicalRatio`](../XuGap/Sprint01WardReadout.lean). Its inputs include an explicit registration of the measured readings with the fixed fit. The underlying phase theorem [`Source.originalBalance`](../XuGap/Sprint01OriginalBalance.lean) obtains the two vanishing Haar integrals from a link flow. It takes neither vanishing integral as a hypothesis. [`Source.measuredDeficit`](../XuGap/Sprint01PhysicalWard.lean) retains their exact values when that flow is unavailable. The [regression](../XuGap/Sprint01Regression.lean) evaluates a fixed exterior-algebra example.

All statements concern one finite cutoff. No error estimate uniform in the cutoff, existence of the full Wilsonian transfer, fitted denominator margin or score change follows here.

## 1. Pin and conventions

The public pin is `efbafbcb5022c49b38caa9f1a00ebfb419678dd5`, tree `fc0a2b0683aa3f8030d1a4fcb8172cd05deeaee9`. [SOURCES.tsv](SOURCES.tsv) identifies the primary passages by path, blob, SHA-256 and line range. The abbreviations below refer to the following documents under `n1/research/overlap_adjoint_20261205` at that pin.

| Name | Source and relevant formula |
| --- | --- |
| Words | `overlap_occupied_words_dec24.md` (1)–(3), mixed blocks and the contraction order |
| Charged | `overlap_charged_action_dec25.md` (1)–(2), $B_N=1$ |
| Local mass | `local_mass_spurion_full_sources.md`, symmetric local mass and source rescaling |
| Super | `overlap_supercurrent_separated_dec25.md` (7), (9), (9a), (9b), (13)–(15) |
| Ward20 | `ward20_current_and_defect.md` (2)–(4), (13), (16)–(19) |
| AP | `overlap_antiperiodic_ward_dec25.md` (1)–(3) |
| Response | `ward_mass_response.md`, the left tags and the six scalar readings |

The pinned physical definitions are `ActualFiniteSU2OverlapU01`, the occupied modules of `XuGap.OriginalMeasure.Occupied` and `ActualU03WardMass948.wardMass`. The [manifest](../sources.json) gives the upstream path and digest.

Work at fixed bare $\beta$, $q=\beta^{-1}=g_{\rm phys}^2/4$, $r_m=1-m$, and $D_m=m+(1-m)D$. Let $w$ be the external slot of a single separated probe, $i$ the active slot, $B=\mathcal X D$, $A=CB$, and $N=C^{-1}=-C$. The site separation implies $N_{wi}=0$. A nearby supported real link curve with entrywise tangent $B$ has $A^T=-A$ by `skewTangent`. The curvature, spin, test, normalization and color factors can be distributed over a finite sum of individual slot readings. They are held fixed in the mass derivative.

## 2. CAR, the three active letters and the two phases

Set $L=\langle\Omega_+,\cdot\rangle$, $v=\mathrm{original}(U)$, $X_i=\mathrm{slotX}(e_i)$, $T_j=\mathrm{slotY}(e_jC)$, and $Y_j=X_j+T_j$. The actual ket convention is $X_i\Omega_+=0$ and $LT_j=0$, as in `SourceCAR.reference_annihilated`, `reference_creation` and Super after (9b). This resolves the reversed dagger in the reference-ket sentence in Words. The mixed coefficient is $\{X_i,T_j\}=C_{ji}=N_{ij}$. For arbitrary $V$, put $Z=LV$, $P_{ab}=LX_aX_bV$, $H_{abjk}=LX_aX_bX_jX_kV$. The pinned `raw_ordered` supplies $i^k$ for $k$ fields. In particular the physical pair has a minus sign, the physical quartet a plus sign.

With $t^2=r_m$, $Y(t)=tX+t^{-1}T$, the pair and quartet are

$$
\begin{aligned}
 i^2 LY_w(t)Y_i(t)V &= -(r_m P_{wi}+N_{wi} Z),\\
 i^4 LY_w(t)Y_i(t)Y_j(t)Y_k(t)V
 &= r_m^2 H_{wijk}+r_m\,\mathcal S(N,P)_{wijk}+\operatorname{pf}_4(N)_{wijk} Z,\\
 \mathcal S(N,P)_{wijk}
 &= N_{wi}P_{jk}-N_{wj}P_{ik}+N_{wk}P_{ij}
    +N_{ij}P_{wk}-N_{ik}P_{wj}+N_{jk}P_{wi},\\
 \operatorname{pf}_4(N)_{wijk} &= N_{wi}N_{jk}-N_{wj}N_{ik}+N_{wk}N_{ij}.
\end{aligned}
$$

[MeasuredCAR](../XuGap/Sprint01MeasuredCAR.lean) proves these identities by moving the final $T$ through the preceding $X$'s to the bra. This works for repeated indices. The four-live-slot value stays an arbitrary coefficient of the same ket. No factorization of that coefficient is used.

Use $NA=B$ and skewness of $N,A$ to contract with $A_{jk}$. Define the RAW components by

$$
\begin{aligned}
 F&=E P_{wi}, & Q&=q\sum_{jk} A_{jk} H_{wijk},\\
 R&=q\bigl(\operatorname{tr}B\,P_{wi}-2\sum_k B_{ik}P_{wk}\bigr),&
 S&=2q\sum_k B_{wk}P_{ik},&
 D_{\rm far}&=2q\sum_k B_{wk}N_{ik}Z .
\end{aligned}
$$

In Lean `Rows.D` denotes $D_{\rm far}$, distinct from the overlap operator. [TripleContact](../XuGap/Sprint01TripleContact.lean) proves $q\sum A\mathcal S=-R-S$ and $q\sum A\operatorname{pf}_4(N) Z=-D_{\rm far}$. The two internal active-slot contractions add. The trace has coefficient one in $R/q$. The two distant terms retain the row $B_{w\bullet}$. They are kept throughout.

Under the extra zero-row hypothesis $B_{wk}=0$ used in `check_overlap_supercurrent_separated_dec25.py`, [`checker`](../XuGap/Sprint01UniformWard.lean) reads
$$
 \tfrac12\sum A_{jk}LX_w X_i Y_j Y_k V
 =\tfrac12\sum A_{jk} H_{wijk}
  -\left(\tfrac12\operatorname{tr}B\,P_{wi}-\sum B_{ik}P_{wk}\right).
$$
This is the checker's `letter_pair - one_slot`. The derivative of the ket in its operator convention has the additional minus from $i^2$. Super (9) itself explicitly specifies FIELD order.

## 3. Identifying the derivative on the original polynomial

The [mass insertion](../XuGap/Sprint01MassCommutator.lean) and [generator](../XuGap/Sprint01MassGenerator.lean) are
$$
 M=-\tfrac12\sum_a X(e_a)X(e_a C),\qquad
 G=-\tfrac12\sum_a Y(e_a)X(e_a C).
$$
The CAR give $[X(f),M]=0$, $[\mathrm{slotY}(z),M]=-X(zC)$, $[X(f),G]=-X(f)/2$, $[Y(f),G]=Y(f)/2$ and $LG=LM$. The left factor in $G$ makes its top-volume test zero.

Write $V_m=\mathrm{fieldKet}(U,m)$. The finite signed permutation sum is differentiable on every blade and hence on the exterior algebra by right induction. Differentiating the pinned contraction equation yields, for all rows $z$ and bras $a$,
$$
 \dot V(\mathrm{remove}_z a)
 =\dot V(\mathrm{raw}_{zCD}a)+v(\mathrm{raw}_{zC(1-D)}a).
$$
The centered equation and the commutators give exactly this equation for $Gv$. Both have zero top test since $V_m$ evaluates to one on the packed volume for every mass. The difference satisfies the homogeneous restoration equation. The pinned `volume_vanish` therefore proves [`ketIdentification`](../XuGap/Sprint01KetIdentification.lean), $\dot V=Gv$, on the support. This includes zero-vacuum strata.

For a centered word $X_l$, [`counted`](../XuGap/Sprint01LegCount.lean) gives
$$
 LX_l Gv = LX_l Mv-\tfrac{|l|}{2}LX_l v .
$$
Thus the external factor contributes $-2,-1,0$ to the derivative of the four-, two- and zero-live-slot terms respectively. This proves the first-order rescaling on the original polynomial independently of any all-mass occupied factorization. The operator calculation with $Y(t)$ above is exact for any supplied ket and $t\ne0$.

## 4. The link derivative and the undivided Haar equation

Take the actual product of SU(2) Haar measures with the collar in the integrand. At the same site $x$, the forward link is left multiplied by $v(t)$, the incoming link right multiplied by $v(t)$, with $v(0)=1$. The incoming tangent is the adjoint-transported direction in Ward20 (2). [HaarTranslation](../XuGap/Sprint01HaarTranslation.lean) derives right invariance from uniqueness of the normalized left Haar measure and proves invariance of the full product under this two-end variation.

For a real path $\gamma$ in the nonzero-density set, let $A_m=\partial_t(CD_m(\gamma(t)))|_0$. Define a linear functional
$$
 I_{A_m}(V)(a)=\tfrac12\sum_{jk}(A_m)_{jk}
   V(\mathrm{raw}_{e_k}(\mathrm{raw}_{e_j}a)).
$$
[PairInsertion](../XuGap/Sprint01PairInsertion.lean) moves a removal through the two appended letters. The two surviving terms have opposite permutation signs and opposite matrix entries. Together they give $+V(\mathrm{raw}_{zA_m}a)$. The top test is zero. As in the mass calculation, the derivative of the actual ordered ket satisfies the same equation and top condition. Consequently [`linkPair`](../XuGap/Sprint01LinkVariation.lean) proves
$$
 \partial_t J_{\gamma(t),m}(w,i)|_0
 = \frac{1-m}{2}\sum_{jk}(CB)_{jk} J_{\gamma(0),m}(w,i,j,k),
 \qquad J_{U,m}(l)=\mathrm{fieldWord}(U,m,l).
$$
This fixes the physical plus sign and the factor $1/2$ without a nonzero Pfaffian.

Let $\rho$ denote `gaugeDensity` and $b$ the separated coefficient. `RegularAt` specifies the actual entrywise overlap tangent, the weighted force $\partial_t(2q\rho)=\rho E$, and $\partial_t b=0$ along this path. [`weightedVariation`](../XuGap/Sprint01LinkFlow.lean) now differentiates $2q\rho b\,J(w,i)$ to get
$$
 \mathcal J_m(U)=\rho b\left(E J_{U,m}(w,i)+q(1-m)\sum_{jk} A_{jk}J_{U,m}(w,i,j,k)\right).
$$
The full gauge weight is included exactly once. `AdmissibleAt` also handles paths on which the gauge density is locally zero. `Flow` requires these alternatives almost everywhere, the identity at $t=0$, and the stated local measurability, integrability and Lipschitz control in the **link variable** at masses near zero. Under those inputs [`integratedFlow`](../XuGap/Sprint01FlowBalance.lean) proves $\int\mathcal J_m=0$ near zero by differentiating a constant Haar integral.

The mass derivative needs no additional domination hypothesis. At each cutoff the signed permutation sum is a finite sum of products of affine entries, so all mass slices belong to the span of finitely many functions of the links. The subspace of integrable, zero-integral functions in that span is closed for pointwise convergence. Difference quotients lie in this subspace. Their pointwise limit does too. See [`MassSpan.integralDerivative`](../XuGap/Sprint01FiniteMassSpan.lean) and [`originalZeros`](../XuGap/Sprint01OriginalBalance.lean). For general integrable slices [`MassSpan.differentiate`](../XuGap/Sprint01FiniteIntegration.lean) proves the full integral derivative by continuity on the finite-dimensional span.

## 5. The exact charge selection and common normalization

[ParticleCount](../XuGap/Sprint01ParticleCount.lean) uses the physical creation and destruction columns. Their count acts by the trace of the filled projector on a filled ket and by the trace of $P_+$ on the reference bra. Its commutator with $X_i$ is $\epsilon_i X_i$, where $\epsilon_i=1$ in the first two spin coordinates and $-1$ in the last two. Since $P_+-\Pi_{\rm Wilson}$ is the pinned axial operator, [`degreeExact`](../XuGap/Sprint01ChargeSelection.lean) gives
$$
 LX_l v\ne0\quad\Longrightarrow\quad \sum_{i\in l}\epsilon_i=\mathrm{indexValue}(r,U).
$$
This statement is over the integers and includes all letters in the measured word. For the projected equations assume $4\mid\mathrm{indexValue}$ on the support. A summand of $M$ appends two equal chiralities, of total charge $\pm2$. Thus unmarked reads require total charge zero modulo four and marked even reads require total charge two modulo four. For a minus probe the active part has charge $-1$ modulo four in the marked term and $+1$ modulo four in the unmarked source. In particular a triple of charge $-3$ belongs to the latter class. The degree rule does not erase that possibility.

The empty mark is zero. [CommonNormalizer](../XuGap/Sprint01CommonNormalizer.lean) applies the finite-dimensional integral argument to the actual weighted sources with continuous mass-independent rows. It uses the pinned integrability, spectral support and positive massless partition results. Hence the derivative of `denominator` is zero, and the derivative of `expectation` divides the integrated $Gv$ insertion by that **one** massless denominator. The proof never divides by a gaugewise empty coefficient. The stronger index divisibility is explicit. Evenness alone does not imply it.

For a separated same-chirality pair, the unmarked pair vanishes. Its leg derivative therefore vanishes. [`sinkPair` and `normalizedSink`](../XuGap/Sprint01SinkOrder.lean) identify the derivative in sink-first FIELD order with the positive probe-first RAW mark. Two left tags also introduce a minus, while four introduce a plus. Moving a single odd probe across a single letter or an ordered triple multiplies the entire corresponding FIELD word by $-1$ in either case, at every mass. The triple is never internally reversed. [OrderRegistration](../XuGap/Sprint01OrderRegistration.lean) registers both conventions against the pinned sources.

The [spin calculation](../XuGap/Sprint01SpinTrace.lean) starts from the actual `chargeSpin` and `gammaSpin`. For a sink spin matrix $S$, a probe matrix $H$, and a matrix unit $E_{iw}$, it proves
$$
 \operatorname{tr}\bigl(T S(zE_{iw})H^T\bigr)=z\sum_{a,b} T_{ab} S_{bi} H_{aw}.
$$
The probe is transposed without conjugation. A matrix has sign $s$ when each nonzero entry sends its column chirality to $s$ times that chirality. The signs multiply in matrix products. The four gamma matrices have sign $-1$, $C$ and the bivectors sign $+1$, and $C\gamma_4$ and the three-gamma supercurrent factors sign $-1$. With an even probe, equal signs of $T$ and the sink force every nonzero trace coefficient to have equal slot chiralities. The $C$ trace of chi and the $C\gamma_4$ traces of the two currents therefore vanish at zero mass by `sinkPair`. This covers either chirality. The signed shifts and clover coefficients can be included in continuous mass-independent weights.

[TraceRow](../XuGap/Sprint01TraceRow.lean) uses the normalized `expectation` of the sink row followed by the probe row. For a selected term, `markedSign` is the positive RAW mark times the trace coefficient and weight, divided by the common partition. [TracePacket](../XuGap/Sprint01TracePacket.lean) takes the real part of each finite sum, as in the ratio checker. It proves `threeZeros`, the six scalar derivatives, `slope` and `shiftedMass`. This specialization removes the three zero-value and six derivative hypotheses of the general quotient calculation. No claim about the imaginary part of arbitrary complex test data is needed.

The spin calculation uses the pinned Weyl matrices throughout. The AP free-field checker writes the three spatial gamma matrices with the opposite sign to the original ratio checker. The temporal pairing, chiral block parities, signed displacement order and scalar quotient agree. No numerical equivalence of the two free-field test programs is assumed.

## 6. The two marked equations

Use $x$ for the weighted and integrated RAW components at $v$, and $dx$ for the same components at $Mv$. The geometric factors $1-m$ are outside $dx$. The physical rows, with the notation of section 2, carry the factors
$$
 r_m\bigl(-F+r_m^2 Q-r_m R-r_m S-D_{\rm far}\bigr).
$$
At the level of the mass jet use $V=v+mMv$ in these components. [`orderedTangent`](../XuGap/Sprint01OrderedInsertion.lean) proves directly on `fieldWord` that the value and first derivative agree with this expression. The external $r_m$ in the four-field term comes from $\partial_t D_m$. The double contact has no extra $r_m$ inside the parentheses.

Write $I_0=\int\mathcal J_0$, $I_1=\int \partial_m\mathcal J_m|_0$. For integrable component rows and the stated selection, $dx.D_{\rm far}=0$. [`measuredDeficit`](../XuGap/Sprint01PhysicalWard.lean) is the exact equation
$$
 (dx.F-dx.Q+dx.R)-\bigl(-2x.Q+x.R+x.S-dx.S\bigr)=-I_1-I_0 .
$$
Before charge selection one retains $-dx.D_{\rm far}$ on the source side. For the registered flow $I_0=I_1=0$, so the two orientations of the same marked row are
$$
\begin{aligned}
 \mathrm{RAW}:&& dx.F-dx.Q+dx.R &=(-2x.Q+x.R)+(x.S-dx.S),\\
 \mathrm{FIELD}:&&-dx.F+dx.Q-dx.R &=(2x.Q-x.R)-(x.S-dx.S).
\end{aligned}
$$
Thus $R_{\rm field}=-x.R$ in the second line. Holding the RAW numbers fixed, the true active value minus the literal-plus value is $-2Q$, and the corresponding marked-source difference is $-4Q$. See `Rows.phaseErrors`. The latter vanishes exactly when $Q=0$.

For the first equation, the pinned annihilator gives $X(fD)v=\mathrm{slotY}(f(1-D)C)v$. Commuting the mark and moving the creation term past the probe yields
$$
 2 L X_w X(fD) Mv=-2L X_w X(f)v+2(f(1-D)C\cdot e_w)Lv .
$$
[FirstRow](../XuGap/Sprint01FirstRow.lean) applies both chirality choices and integrates the equality. [`secondTraceE1`](../XuGap/Sprint01ChiralShift.lean) writes the actual $P_+DP_-$ projection for a minus probe. For a uniform profile the centered and symmetric physical perturbations coincide. For a nonconstant diagonal profile the difference of the two first-order off-diagonal entries is $(f_i-f_j)D_{ij}/2$, equal to $6/25$ in the mixed-block test. This argument concerns a uniform mark.

## 7. Same-input algebraic test

The insertion here is skew but violates the Hermiticity constraint on a Wilson-link tangent. See the [matrix calculation](../Mass/README.md#4-what-the-fixed-input-distinguishes). The calculation tests the sign at a fixed algebraic input.

Let $e_{ab}$ denote the elementary skew edge with entries $+1$ at $ab$ and $-1$ at $ba$. Take two independent mixed Words blocks, each in order $+,+,-,-$, with $c=3/5$, $s=4/5$. Use
$$
 w=2,\quad i=7,\quad
 N=e_{01}-e_{23}+e_{45}-e_{67},\qquad A=e_{14}+e_{61},\qquad B=NA .
$$
Here $N_{27}=0$ and $B_{2k}=0$. In the physical centered coefficient chart start from the original exterior vacuum `unitSource`. Apply the four factors $c+s\,\mathcal C_q\mathcal C_p$, where $\mathcal C_j$ denotes the right-removal dual at coordinate $j$, for the oriented pairs $(0,3),(2,1),(4,7),(6,5)$. More precisely [`cell`](../XuGap/Sprint01MixedCells.lean) is defined by its action on the right-removal duals, with no choice of Grassmann ordering left implicit. The resulting **same** ket gives $Z=c^4$ and
$$
 P=Z(s/c)(e_{03}-e_{12}+e_{47}-e_{56}).
$$
The four-slot test is independently obtained by two right contractions per cell, using `cellFour`. It agrees with the mixed-block Pfaffian test in [FixedInput](../XuGap/Sprint01FixedInput.lean) after the exact contraction by $A$.

With $q=1$ and zero force, [`actualChecker` and `measuredRegression`](../XuGap/Sprint01Regression.lean) give the following values by rational arithmetic in Lean.

| Read | Exact value |
| --- | ---: |
| Half-weighted checker | $252/625$ |
| $Q_{\rm raw}$ | $288/625$ |
| $R_{\rm raw}$ | $-216/625$ |
| $-Q+R$ | $-504/625$ |
| Correct $-2Q+R$ | $-792/625$ |
| Literal RAW $2Q+R$ | $72/125$ |
| Correct minus literal | $-1152/625$ |

The test refutes equality of the two CAR expressions on unrestricted skew insertions. It supplies no example of a physical gauge trajectory.

## 8. The exact AP profile, fixed fit and ratio

[`apProfile`](../XuGap/Sprint01HaarTranslation.lean) uses all four original `advance` permutations and `spinSeam`. The incoming edge uses its own forward-link seam. For
$$
 D_\mu^0 f(x)=\tfrac12\left(\epsilon_\mu(x)f(x+\mu)-
                      \epsilon_\mu(x-\mu)f(x-\mu)\right)
$$
one has $\sum fD_\mu^0 J_\mu=-\sum (D_\mu^0 f)J_\mu$. Define $d_S,d_T$ to be the two marked shifted currents $a^4\sum_{x,\mu} f(x)D_\mu^0 J_\mu(x)$, in the common physical units of the read. Order the five fixed coordinates as $w=(v_1,v_2,x_1,x_2,x_3)$, put $u=(x_1-v_1,x_2-v_2)$, and write $H_3$ for the marked third bare column. [`bareShift`](../XuGap/Sprint01BareProfile.lean) gives
$$
 \mathrm{bare}(w)=u_1d_S+u_2d_T+P_{\rm err}+x_3H_3,\qquad
 P_{\rm err}=a^4\sum_{x,\mu}(a\partial_\mu f-D_\mu^0 f)(v_1 S_\mu+v_2 T_\mu).
$$
Thus the profile enters with a plus in the reconstructed bare reading and a minus when solving for the shifted current.

At the fixed massless fit let $W$ be the five-coordinate linear read of Super (13), $\mathcal D$ the bare reconstruction, $\Delta=1-\mathcal DW$, and $\mathcal M$ the physical marked read. The fit, direction and reconstruction are held fixed in the mass derivative. Let $q_N$ be the cubic **label** in the same units, distinct from the coupling $q$. Writing $E_2^c=E_2^b-2q_N$ for the correction of a literal-plus RAW transcription, [Matching](../XuGap/Sprint01Matching.lean) gives at fixed $k$
$$
 \Delta(k_1 E_1+k_2 E_2^c)-\Delta(k_1 E_1+k_2 E_2^b)=-2k_2\Delta(q_N).
$$
The change in the opposite-charge source minus the measured discrepancy is therefore
$$
 -4k_2\,\mathcal U(q_N)+2k_2\,\mathcal M(\Delta(q_N)),
$$
where $\mathcal U$ is the unmarked read. Retaining a direction that annihilated the old third coordinate produces $x_3=-2k_2 W(q_N)_4$ with zero-based indexing. The repaired direction $z(W(E_2^c)_4,-W(E_1)_4)$ annihilates the new coordinate exactly. Nondegeneracy and the choice of normalization are separate. `directionChange` applies to either $W$ or $\Delta$ when the direction changes. `profileChange` includes the corresponding change in $v$.

In [FittedReading](../XuGap/Sprint01FittedReading.lean) each panel is a finite sum of the actual first and second rows above. Its inputs record how the three bare reads are calibrated. Set $E=k_1E_1+k_2E_2$, $w=W(E)$, $C$ the panel's chi reading, $L_1,L_2$ the two distant remainders, and $O$ the unmarked opposite source $-2Q+R$ in RAW units. Then `Fitted.undivided` proves
$$
\begin{aligned}
 u_1(d_S+A_0d_T+2C)={}&2(u_1-k_1)C+k_1L_1+k_2(O+L_2)-\mathcal M(\Delta E)\\
 &-P_{\rm err}-x_3H_3+(u_1A_0-u_2)d_T .
\end{aligned}
$$
No division is used here. For $u_1\ne0$ denote the right-hand side divided by $u_1$ by $\mathcal R(A_0)$.

The pin uses six independent scalar readings in sink-then-probe order. Set $A_0=-s_1/\tau_1$ at zero mass. Assuming $c_1=s_2=\tau_2=0$ there and $c_2\tau_1\ne0$, the [quotient derivative](../XuGap/Sprint01ShiftedRatio.lean) and [`physicalRatio`](../XuGap/Sprint01WardReadout.lean) give
$$
 \mathfrak m'_0=\frac{s'_2\tau_1-s_1\tau'_2}{-c_2\tau_1},
 \qquad
 \mathfrak m'_0-2=-\frac{s'_2+A_0\tau'_2+2c_2}{c_2}
                 =-\frac{\sum_\sigma\mathcal R_\sigma(A_0)}{c_2}.
$$
The last equality uses the registered chiral sums for $c_2,s'_2,\tau'_2$. No individual chiral denominator is introduced. Equivalently, with $s_1=-b_1$ and $s'_2=-2c_2-b'_2$, `defectForm` is
$$
 \mathfrak m'_0-2=\frac{b'_2\tau_1-b_1\tau'_2}{c_2\tau_1}.
$$
All derivatives here are in the dimensionless bare mass variable. A common odd reversal leaves the ratio unchanged. Exchanging the relative phase of one cubic term does not have this invariance.

## 9. Scope and replay

* The ordered polynomial identities, the link variation formula for differentiable supported curves, the integer degree selection, the AP summation by parts and the fixed exterior regression are finite identities. The projection and vanishing denominator derivative require the stated index congruence. The raw derivative at a supported configuration and the link-pair variation do not require it.
* The physical Haar consequence uses `Source.Flow` and `FiniteReads`. An application must supply the actual generator curve, the collar and overlap tangents, separation of the probe coefficient along the curve, the almost-everywhere support alternative and local integrable control for the link variation. These hypotheses do not assume the marked equation. For incident probes, further gauge-coefficient and coincidence terms have to be included.
* The fitted quotient requires the physical maps and fixed bare read identifications, the actual clover and displacement coefficients of the finite packet, the common spin and normalization factors, the three registered chiral sums and the nonzero factors. There is no construction here of the entire stationary RG fit, proof of index transport for all configurations, uniform decay bound for the distant rows or discrepancy, or estimate forcing the final remainder to vanish.

[Replay and the full source inventory](../REPLAY.md).
