# Independent scope review of the two-interval selection and the magnetic readings

**Reviewer** — independent GPT-6.3 Astra AI reviewer, separate from proof writer, same model family, no maintainer or grading authority.

**Frozen PR #1589** — commit `5fa31f37472214c21bc8ca203415ab587ebfae4b`, directory `n1/research/mass_gap_mass_flux_and_sharp_magnetic_readings_20261229`, tree `68fa22e6907b39d50fbe7378f082f9b2fdcafc9d`.

**Finding.** I found no blocking error in the conditional results stated in `README.md` lines 3–16. I accept the finite magnetic comparison and the two-interval selection with the hypotheses below. I also accept the scalar and analytic refinements as written proofs. An unconditional physical application would require additional data on the very same configurations or selected limits. I did **no independent Lean compilation**. My checks covered the frozen text, proof arguments, declarations, source identities, import graph and exact scalar arithmetic. The kernel run is reported separately in `REPLAY.md`.

| Result | Evidence at this revision | Essential restriction |
|---|---|---|
| Two magnetic minima and the four-dimensional kernel | Sprint 78 declarations and `78/PROOF.md` | One supplied Band, one patch, readiness and the appropriate common delays |
| Sharp scalar endpoints, exact sampled weight and narrower fixed-displacement windows | `Response/SHARP.md` and rational checks | Abstract optimality concerns the scalar tests. The magnetic estimates use additional word and column identities |
| Uniform energy cost, deterministic periods, almost-everywhere selection and conditional plateau | Sprint 80 declarations and `80/PROOF.md` | The Lean selection uses $J=[c,T]$. The negative part in the recurrence uses $I=[0,T]$ |
| Selection on $I$, simultaneous bounds for A and P deficits, and physical interpretation | `Full/README.md` | Written argument after the analytic cutoff limit. The original physical compactness, Ward and probe inputs remain necessary |

Line numbers refer to frozen files. Local module references such as `78BandBounds` mean `XuGap/Sprint78BandBounds.lean`. Upstream references start at `n1/research/`. `O` denotes `overlap_adjoint_20261205/`, `MG` denotes its `MagneticGrid/` directory, and `Vacuum` denotes `O/overlap_vacuum_energy_zero_dec26.md`. The Sprint 26 and 40 modules are under `XuGap/` in `mass_gap_physical_pair_slots_and_boundary_spectra_20261229/` and `mass_gap_coincident_and_separated_ward_measurements_20261229/` respectively.

## 1. Which magnetic graph and which delays?

**Operator and domains.** I used the complementary native sign projection and the reversed native chirality in `O/overlap_magnetic_native_dec28.md` lines 18–35. In physical coordinates let $P$ project onto plus, $Q=1-P$, and $F$ onto the final graph. Direct multiplication in half-overlap units gives
$$
D_F=(2P-1)(F-Q)=PF+Q(1-F),\qquad
D_F^*D_F=D_FD_F^*=PFP+Q(1-F)Q.
$$
The kernel splits as $Z=P\cap F^\perp$ and $M=Q\cap F$. The two ratios are for $1-F$ on $Q$ and $D_F$ on $Z^\perp$. A nonzero $M$ makes both minima zero. Otherwise adjoint transfer of the opposite floor to $Z^\perp$ and restriction back to $Q$ give equality. Identifying $Z^\perp$ with the full kernel complement requires the exclusion of $M$. The Lean `bracket` gives universal lower bounds and **one nonzero upper witness** in both domains. Its upper inequality uses $D_F$ on that vector, whose norm there equals the opposite norm. It does not define or compute a minimum.

See `78/PROOF.md` lines 5–46, `Response/README.md` lines 36–67, `78GapInterval` lines 15–28, `MG/BothTrials.lean` lines 16–46, `Sprint26Source.lean` lines 21–35 and `Sprint26Overlap.lean` lines 17–23, 51–57 and 86–96.

**Shared data.** Fix $s,B$ and a ready positive $n$ with frequency $K$. In particular $n=4kK$, $K\ge s.J$, $n\ge32$, and $2|2B+D|/\epsilon\le n$. Here $0<\epsilon=s.\epsilon\le1/4$, $t=(1+DC)\epsilon\le1/1024$ and $12(\epsilon+32t)t\le\epsilon$. Take one `d : Band U B` with $U$ in the open linkwise $n^{-4}$ patch of the shifted reference. The Band supplies the weighted graph bound, transport and comparison. The final $F$ projects onto the range of $H+C_0$. The two costs $B/n^2$ and the patch cost give the moved comparison $|2B+D|/n^2$. Passing to the unshifted word adds $DC\epsilon/n$. Both comparisons use `d.width` and `d.F`. Combining different successful configurations or widths would invalidate the argument.

The graph calculation in `78BandBounds` lines 28–61 stops before any final gap estimate. The low tests on $A\subset P$ and $W\subset Q$ cost $t/n$ and the two complementary floors are $1/(6n)$. I checked the six and two trial dimensions and $\dim P-\dim F=4$ against `MG/WordTrials.lean` lines 54–70, `MG/BandCount.lean` lines 18–54 and 82–90, and `MG/BandFloor.lean` lines 17 and 43–76. The underlying inputs are `MG/GridChoice.lean` lines 17–73, `MG/AbsorbShift.lean` lines 27–28, `MG/HaarPatch.lean` lines 20–31, `MG/BandData.lean` lines 22–56 and 79–94, and `MG/MotionPrice.lean` lines 19–51.

**Geometry and pairing.** Set $H_r=F\cap W^\perp$ and $L=P\ominus PH_r$. The low test makes $F|_W$ injective and $F=FW\oplus H_r$. On $H_r$, $Qu\perp W$, so the adjoint of $F|_{Q\ominus W}$ gives $\|Pu\|\ge\|u\|/(6n)$. Thus $\dim L=6$. Lifting $(1-L)p=Pu$ for $p\in A$ gives
$\|(1-L)p\|^2=|\langle u,Fp\rangle|\le6t\|(1-L)p\|\|p\|$.
Equality of the ranks permits reversal using the least singular value of the projection between the spaces. This gives $\|L-A\|\le6t$ before the kernel count.

The physical map $(-iv_0,iv_3,-v_1,v_2)$ sends the two neutral spin slots to $-e_2,e_3$ with zero-based indices. Including the site minus sign gives $Jw_1=w_0,\ Jw_0=-w_1$. The antiunitary preserves the range of $H+C_0$ by transport, and preserves $P,W^\perp$, hence $H_r,L$. Thus $LF$ takes the pair to equal-norm orthogonal partners, including the case of two zeros. It follows that
$n\|LFw\|=m\|w\|$ on $W$, where $m=n\|LFw_1\|\le t$. Pairing the initial columns without checking the final projected response would leave a gap here.

See `78/PROOF.md` lines 48–116, `78ReceiverAngle` lines 16–87, `78NeutralPair` lines 18–111, `Sprint26TrialRead.lean` lines 46–85, `Sprint26GraphAngle.lean` lines 85–98, `MG/SpinRead.lean` lines 21–25, `MG/PhysicalGrid.lean` lines 23–41, `MG/PairedGrid.lean` lines 57–61 and `MG/GraphReality.lean` lines 17–72.

**Gap bound and common witness.** In $x=Fw+u$ with $u\in H_r$, write $z=\|(P-L)x\|$, $R=\|(P-L)Fw\|$, $q=\|LFw\|$. Then $\|u\|\le6n(z+R)$ and $R^2+q^2\le(t/n)^2\|w\|^2$. Minimizing $z^2-36g^2(z+R)^2$ gives $-36g^2R^2/(1-36g^2)$ for $0<g<1/6$. Consequently $nq\ge\sigma\|w\|$ with $0\le\sigma\le m$ and
$g^2(1+36t^2-36g^2)\le\sigma^2$
suffice for the floor $g/n$. In particular $g=m/(1+18t^2)$ works for $m>0$.

For the upper bound choose $u$ cancelling the regular plus component of $Fw_1$ in $y=Fw_1-u$. Then $\|Py\|=m/n$ and $\|y\|\ge\sqrt{1-(t/n)^2}\ge1-t^2$. Thus $z'=Qy\ne0$. Cauchy–Schwarz in $\|z'\|^2=\langle Fz',y\rangle$ gives the ratio at most $\|Py\|/\|y\|$ by Pythagoras. For either minimum $\gamma$,
$$
m/(1+18t^2)\le n\gamma\le m/(1-t^2).
$$
For $m=0$ nonnegativity and the same witness suffice. For $m>0$ the endpoint ratio is below $1.000019$. This is relative precision given a measurement. Readiness already excludes zero via the older compressed bound.

See `78/PROOF.md` lines 148–207, `78GapPrice` lines 15–77, `78OppositeWitness` lines 15–88, `78GapInterval` lines 18–85, `Sprint26ResponseGap.lean` lines 19–42 and 87–98 and `Response/README.md` lines 100–122.

**The extra information at the two delays.** The `responseDelay` in `ready` gives the compressed `responseBound`. Its abstract tests allow a paired plane with sine $\epsilon/(16n)$ and scaled mixed response at least $\epsilon/32$, so the stronger floor cannot follow just by unpacking that implication. The actual `pairDelay` takes the maximum of `common_gram preferred_gram` and `response_error (2*B+s.D)` at this $\epsilon$. For each index $j=0,1$ the resulting $v=\|R_j\|$ satisfies $v^2\ge11/12$ and $\delta=n\|D_Fw_j-\mathrm i\epsilon V_j/(\sqrt2 n)\|\le\epsilon/32$. The diagonal estimate is $m\ge\epsilon v/\sqrt2-\delta-6t^2$. In the regular correction the lift costs at most $6t$ and the scaled plus test costs $t$. Pairing avoids the $\sqrt2$ loss for arbitrary superpositions. Paying that loss gives $\sqrt{11/24}-\sqrt2/32<0.64$ even before further losses. The earlier $3/5$ calculation survives that loss since $2/3-3/64-1/64=29/48>(3/5)(1+6/1024)$.

The small-shift condition gives $\epsilon/64-6t^2\ge3t\epsilon/16$. This pays the price for $g=(\sqrt{11/24}-3/64)\epsilon>0.63\epsilon$ in `original_band`, hence also `three_fifths`. Positive opposite floor and index give $\ker D_F=Z$, $\dim Z=4$, $M=0$. The plus complementary test makes the projection of $Z$ into $A$ injective with squared floor $1/(1+36t^2)$ by splitting a zero vector into trial and orthogonal parts. Its adjoint gives that Gram bound on the survivors in $A$, with two lost dimensions.

For the better floor, column 1 contains a positive reader and an unused conjugate lower colour of equal norm. The latter is orthogonal to all six columns by colour or spin, including the other residue. Hence $AV_1=R_1$ and $\|V_1\|=\sqrt2 v$. Applying the angle bound only to the signal and contracting the error gives
$|m-\epsilon v/\sqrt2|\le\delta+6t\epsilon v$.
I checked $(0.7071-6/1024)0.9574-1/32>0.64(1+18/1024^2)$. Thus `frozen_pair` returns the $16\epsilon/(25n)$ bracket. The kernel and Gram statements come from `original_band` on those same data.

See `78/PROOF.md` lines 118–171 and 209–245, `78DiagonalRead` lines 15–88, `78FullResponse` lines 17–84, `78EffectiveError` lines 16–57, `78BandBounds` lines 18–26 and 65–104, `78OriginalGrid` lines 18–61 and `78PairedBand` lines 15–33. Cross-checks include `Sprint26ChargedRead.lean` lines 25–45, the Sprint 26 directory's `Band/README.md` lines 75–125, `MG/SignalBound.lean` lines 16–25 and 91–97, `MG/NeutralError.lean` lines 54–71, `MG/NeutralTaylor.lean` lines 37–42 and 57–60, and `MG/NeutralRead.lean` lines 52–81.

**Order of limits.** For fixed $s,B$ and $0<r\le1/8$, take a grid threshold above both $C_G/r$ and $(|2B+D|+C_T)/(r\epsilon)$ before quantifying over ready grids and all supplied Bands in the patch. Then $|v-1|\le r$, $\delta\le r\epsilon$ and
$|n\gamma/\epsilon-1/\sqrt2|\le6t+2r+18t^2$.
At $r=1/20000$ this gives $[0.701,0.714]$. For fixed $j$ with $3^j\ge s.J$, a single cutoff on $l$ works for **every** $i$ at $n=32\cdot3^i3^l$. Intersect with the pair delay for the joint assertion. Given $\rho>0$, require $t\le\rho/14$ first and take $r=\min(\rho/4,1/8)$, since $18t^2\le t$. Scaling $\epsilon$ by $0<\lambda\le1$ scales the left side of the smallness inequality by $\lambda^2$ and the right side by $\lambda$. This preserves the inequality but changes the reference, patch and possibly the delay. The witnessed upper bound establishes sharp leading behavior along supplied families in this ordered regime. It supplies neither such a family nor a universal exact limit at fixed positive shift.

See `78/README.md` lines 24–47 and 60–75, `78/PROOF.md` lines 247–302, `78FineDelay` lines 15–54, `78Calibration` lines 14–84, `78OriginalGrid` lines 65–75 and `78PairedBand` lines 35–54.

## 2. Finite displacement beyond the Lean constants

These four checks concern `Response/SHARP.md`. I treat all four as paper arguments. The script in `Response/endpoint_check.py` lines 7–79 checks rational inequalities and particular controls.

**Scalar optimum, lines 17–119.** On $W\oplus R=Q$, $R=Q\ominus W$, compress $1-F$ to a block matrix with diagonal $xI,C$, lower left block $B$ and $C\ge kI$, $k=(6n)^{-2}$. Here $x=\|(1-F)w\|^2\le(t/n)^2<k$, $a=1-x$, $q=m/n$ for unit $w\in W$. Commutation with $J$ makes the Hermitian Schur complement scalar on the pair. Its scalar
$f(z)=x-z-\langle Bw,(C-z)^{-1}Bw\rangle$
is strictly decreasing, nonnegative at zero and nonpositive at $x$. Block elimination gives the lowest squared gap at its unique root, of multiplicity two **on $Q$**.

I checked the denominator by minimizing $\|w+r-y\|^2$ over $r\in R,y\in F$ in reverse order. After eliminating $r$, write $y=Fb+u$ with $u\in H_r$ and cancel its regular plus part. Since $Wy=ab$, the remaining minimum is that of $q^2\|b\|^2+\|w-ab\|^2$. Thus $h=f(0)=q^2/(a^2+q^2)\le x$, or $q^2\le ax$. The resolvent identity at $z=\gamma^2$ yields $h\le z[1+(x-h)/(k-z)]$. Hence the smaller root of $z(k+x-z)=kh$ is a lower bound. Cancellation at $b=w$ gives an upper bound $q^2/a$ because $\|Fw\|^2=a$ and the minimum on $F$ for $P$ agrees by adjoint duality.

For the proposed scalar blocks $T_y$ the two determinants are $yh$ and $a-y(1-h)$. With $y=k$ or $a/(1-h)$ they give positive contractions. The isometry $(\sqrt{T_y},\sqrt{1-T_y})$ realizes the compression and the four vacant plus directions restore the index. Tensoring by the partner pair preserves the required symmetry. The smaller eigenvalue realizes each respective endpoint. For $0<q^2<ax$ the polynomial at $q^2/a$ has slope $h-q^2/a>0$ in $y$ and is negative at $k$, so the endpoints differ even with $x,q$ fixed. At fixed feasible $q>0$, $h'/h\le2/a\le1/(k+x)$ makes the lower root nonincreasing, while $q^2/a$ increases. Thus one may replace $x$ by its ceiling throughout. The case $q=0$ gives two zero endpoints directly. This optimality covers the scalar data alone.

**Spectral estimate, lines 121–206.** Let $G=n(F-Q)$, $\alpha=DC\epsilon+|2B+D|/n$, $u=\alpha+\mathrm{trialCost}(0)/n$, $b=1/2-\alpha$, $d=u/b$, $s_0=\sqrt{1-d^2}$. The actual trial witness in `MG/TrialDelay.lean` lines 16–44 gives $u<t-5\epsilon/12$. The images $GA,GW$ lie in orthogonal subspaces, so the trial norm on $T_0=A\oplus W$ costs $u$ once. The codimension-eight test in `MG/EightRead.lean` lines 66–74 bounds the rank of $E=1_{[0,b)}(|G|)$ from above. The inequality $\|(1-E)T_0\|\le d<1$ gives rank eight and $\|E-T_0\|\le d$. Commutation of $G^2$ with $P,J$ gives six plus and two minus dimensions, with scalar squared gap on the latter. Hence $\|EGw\|=n\gamma\|Ew\|$.

For the two unit signal directions $r\in A,z\in P\ominus A$, the lower estimate on $\|E(r+z)\|$ is $s_0-d$. The upper estimate is $s_0+d$ by maximizing $\sqrt{1-j^2}+j$ for $0\le j\le d$. From $\epsilon\ge384t^2/(1-12t)$ and the derivative bound in the stated range I obtain $d\le213/129331$. On $Q\ominus W$ the improved squared floor is $(b^2-u^2)/n^2$, while $x\le u^2/n^2$. The ratio of the **gap** endpoints for measured $m>0$ is at most $(1-d^2)^{-1/2}<1.00000136$. The square root matters here.

**Sampling, lines 208–254.** The zero residues, Gaussian normalization and sampling convention agree with `mass_gap_native_p_alternative_20261228/NativeMagneticNeutralLift947.lean` lines 10–19, `mass_gap_magnetic_smooth_grid_20261228/MagneticGroundCover947.lean` lines 13–25 and 37–53, and `MG/ReflectedGram.lean` lines 68–76 and 96–119. In each plane of degree $m=1,2$ the transverse sum leaves differences $(n/m)p$, even since $4\mid n$. Completing the square permits an integer reindexing. The remaining normalized periodized Gaussian has Fourier coefficients $\exp(-\pi k^2/(2m))$. Averaging keeps $k\in n\mathbb Z$, giving a second copy of $H_m(n)$. Reflection permutes the grid up to phase. With the four-dimensional $n^{-2}$ amplitude the norm is $v=H_1(n)H_2(n)$. The geometric majorant with $16^{-256}$ gives $1\le v<1+10^{-300}$ for $n\ge32$. This removes the separate Gram requirement for these written windows while retaining the indicated actual column error.

**Quadratic improvement, lines 256–355.** With charged projector $S$ and $N=1-S$, the zero-shift word preserves both sectors. The diagonal seam and the derivative of the first-axis Cayley link make the first variation exchange the two sectors in the adjoint representation. This also holds for the inverse step at the previous site by differentiating the inverse. A path of length $l$ costs at most $lM_2+l(l-1)M_1^2$ in its second derivative. The uniform second absolute moment justifies summing the remainders. This yields $\|[G,N]\|\le\alpha$ and
$p_n=\|SGr\|\le(|2B+D|+M\epsilon^2+\mathrm{trialCost}(0))/n$.
Only the reference word is differentiated.

For $y=R_hz$ where $R_h$ inverts $G$ on $1-E$ and vanishes on $E$, $Nz=0$ and $[N,T_0]=0$ imply $\|ENy\|\le d/b$ and $\|(1-E)Ny\|\le(d^2+\alpha/b)/b$. Combining in quadrature gives $\|Ny\|\le3d/(2b)$. Since $\langle z,r\rangle=0$, the absolute cross term equals $|\langle y,Gr\rangle|\le p_n/b+3d^2/2$. The diagonal contribution adds at most $d^2/2$ in the normalized square. For fixed $s,B$, the limiting $d$ is at most $157/129379<0.001214$, so one further tail gives $d\le0.001214$, $p_n/b,\delta/\epsilon\le10^{-8}$ uniformly over permitted Bands. The integer onset depends on the source constants.

I checked the links and summability against `MG/GridLift.lean` lines 77–87, `MG/ThetaEdge.lean` lines 22–31, `MG/CayleyLink.lean` lines 21–35, `MG/ColorRead.lean` lines 19–41, `MG/OffsetPrice.lean` lines 26–28 and 37–67, `MG/WordPrice.lean` lines 29–56 and `mass_gap_native_operator_moments_20261228/ActualNativeBandKernel.lean` lines 60–79. The resulting bounds agree with `Response/README.md` lines 3–20.

| Additional control on the same ready Band | Written enclosure for $n\gamma/\epsilon$ |
|---|---|
| $\delta/\epsilon\le1/32$ | $[0.67469,0.73953]$ |
| $\delta/\epsilon\le1/20000$ | $[0.70589,0.70833]$ |
| The further fixed-selection tail above | $[0.7071046,0.7071095]$ |

## 3. Which quotient and which interval?

**Cutoff and removal.** Here A is antiperiodic on all axes and P has periodic spin with only $b_{12}=1$. The comparison uses the same period, depth, numerical bare coupling, waves, field coefficients and compensating scalar. The denominator of the P insertion is $\mathcal Z_A$, so $w_P(1)=r=D^P/D$. The smaller P torus of the later gap application plays a separate role. Choose one $N_j$ first, with the limits for every fixed period exponent $i$, shift $N_j+\ell K$ and fixed level. Write $V_i=3^{4i}$, $V_0(i)=n_0^4 V_i$, $v=-\log r/V_i$. Here $I=[0,T]$, $J=[c,T]$, $1\le c=C_1<T=R_x/8$. Write $h$ for the positive stride called `B.k` in Lean and $\rho=3^{-4h}$.

The nontrivial holomorphic denominator has finitely many real zeros on $I$. The limiting order $0\le D^P\le D$ bounds the quotient even on a one-sided real approach to an endpoint. A smaller vanishing order upstairs would contradict that bound. Thus removal works also at the endpoints, initially permitting a zero extension if the numerator vanishes identically. For $x\in J$, the smaller-box argument tends to $f(x)\in[x-c,x-1]$. Strict increase makes the preimage of the old finite bad set finite. Exclude it and the new bad set, use uniform convergence at the moving arguments and divide only after eventual nonvanishing. Continuity now gives
$$
r_{i+h,\ell}(x)=r_{i,\ell+1}(f(x))\quad(x\in J).
$$
Convergence of the finite quotients at common zeros is unnecessary and in general unjustified. In Lean, `Cutoff.same` requires the matched quotient equality at every included depth when the denominators are nonzero. `Cutoff.shifted` proves the limiting shift using the supplied continuous extension. `Analytic` already requires a derivative on $I$ continuous there, the upper bound, finite nonpositive set given a positive witness, and base lower bounds uniform in the shifts. Holomorphic division is a paper step.

See `80/PROOF.md` lines 3–39 and 53–57, `Full/README.md` lines 5–24 and 42–48, `80Cutoff` lines 12–68, `80WardTrace` lines 64–89, `Vacuum` lines 91–169, 230–231, 330–344 and 441–494, and `O/overlap_division_target_dec24.md` lines 11–24.

**Sign, trace and positivity.** Only P allows the periodic complementary test. Its conserved contribution vanishes. Summing A's $m\chi_j t^\mu$ with the subtraction factor $-r$ gives $-rmV_i t^\mu$. Uniqueness of the localization limit and independence of the four spin matrices give $a\Theta_{\mu\nu}=-rmV_i\delta_{\mu\nu}$. With $a>0$, $e=-m/a$ and the supplied stress derivative this yields
$r'=-4\kappa V_i e r$, so $v'=4\kappa e$. The comparison is a limit in localization scale. The Lean stress coefficients are real and the independence is over $\mathbb R$. A complex-valued source must justify the real identification. The trace coefficient $\kappa=(\pi^2/3)\beta'_\infty$ persists on refinements by fixed-level holomorphic convergence followed by the $1/[399(1+\log x_q)]$ tail. No derivative of $\kappa$ is used.

For the base periods use the uniform positive lower bound. Induct simultaneously for all shifts. The shift supplies positivity on $J$ from the earlier period, hence a witness at $c$. If a last zero $z<c$ remained, then on $z<x\le c$ integration gives
$v(x)\le v(c)+4b\int_0^c e^-$.
This contradicts divergence as $x\downarrow z$, including $z=0$. Finite exceptional points cause no jump because the extended ratio is differentiable across them and positive on the integration segment. Thus the orders actually agree at denominator zeros. The primitive holds between any two points of $I$ without evaluating a Ward identity at a zero. The Lean proof uses integrability of the full weighted energy for the positivity step.

See `80/PROOF.md` lines 41–64, `Full/README.md` lines 50–68, `80WardTrace` lines 22–94, `80LogRatio` lines 16–111, `Vacuum` lines 348–433, 496–505 and 512–519, and `O/overlap_trace_action_dec26.md` lines 82–104, 374–389 and 513–532.

**Two measures.** Put $E_{i\ell}=\int_I e^-_{i\ell}$, $E_i=\sup_\ell E_{i\ell}$, $u_{i\ell}=\sup_J v_{i\ell}$, $U_i=\sup_\ell u_{i\ell}$. The uniform exponential moment for $H$ and growth bound $|e|\le C\exp(\theta H/2)$ control the contribution from $H>R$ by $CD_*\exp(-\theta R/2)$. On the remaining good set a uniformly negative excursion along increasing exponents would give a convergent subpair with $m_0\le0$, $a_0>0$ and negative $-m_0/a_0$, a contradiction. The compactness premise must allow **varying shifts and displacements**. This proves $E_i\to0$.

Integrating on the old box from $f(x)$ to $x$ costs the negative part on **all of $I$**, since $f(c)$ can be zero. Induction gives finite shift suprema before taking
$U_{i+h}\le\rho(U_i+4b E_i)$.
Iteration in each residue class and the geometric tail give $U_i\to0$. The signed trace on $J$ has absolute value at most $u_{i\ell}$ since both $v(c),v(T)$ belong to $[0,u_{i\ell}]$. With $0<p\le\kappa\le b$, these give the uniform inner cost
$$
\int_J|e_{i\ell}|\le B_i=U_i/(4p)+(1+b/p)E_i\longrightarrow0.
$$

**Extension on paper.** On the full interval use instead
$$
v(x)+4\int_x^T\kappa e^+=v(T)+4\int_x^T\kappa e^-\le u_{i\ell}+4b E_{i\ell}.
$$
Dropping the positive integral bounds $v$ everywhere. Dropping $v(0)\ge0$ at $x=0$ and adding the negative part gives $\int_I|e|\le B_i$ with exactly the same cost. The full signed trace lies in $[-4bE_{i\ell},u_{i\ell}]$. The proof needs only its upper bound.

**Check against both single-measure substitutions.** In `80/COUNTEREXAMPLE.md` lines 3–56, $j=\lfloor i/h\rfloor$ increases by one per stride and $V_{i+h}\rho=V_i$, giving the exact shift $x-c$. The derivative is $O((1+j)\rho^j)$ uniformly. The prescribed disk bound follows from $\lambda c\cosh^2(\pi R/P)<4h\log3$. At $j=nM-1$ the argument is $x-nP$ and $\sin^2(\pi x/P)$ has positive minimum on $J$. Both $u_{i\ell}$ and the inner negative integral are then $o(\rho^j)$, while $v_i(0)=\rho^j$ and $v_{i+h}(c)=\rho^{j+1}$. Thus no fixed multiplier repairs the inner-only recurrence, and the absolute full trace exceeds the original inner supremum by an unbounded factor. The example refutes the two substitutions with that supremum. It is consistent with uniform decay and with the older abstract theorems under their own premises.

See `80/PROOF.md` lines 65–94, `Full/README.md` lines 70–97, `80Boxes` lines 27–84 and 91–144, `80Intervals` lines 12–76, `Vacuum` lines 618–635 and 637–656 and `mass_gap_u05_actual_energy_deficit_selection_20261229/OriginalU05EnergyUniformFull851.lean` lines 10–31 and `OriginalU05EnergyActualSelection851.lean` lines 11–35.

## 4. Common selection, flux and heat measurements

**Quantifiers.** Fix the analytic sequence. Lean chooses one deterministic strictly increasing $s$ with $E_{s(n)},U_{s(n)},B_{s(n)}<2^{-n}$ from $n=0$. The Lean `fullSeries` covers only the negative part on $I$. The integral bound of one for absolute energy on $J$ starts at **$n=1$** and allows any prescribed sequence of shifts. Intersecting countably many conull sets gives pointwise absolute summability for every fixed shift. Fatou on the same $s$ gives bounded shift-zero deficits after an increasing thinning $k_\delta$ for almost every $\delta\in J$, with regularity for every box. The construction predicate $G(s,\delta)$ can remove an additional null set for that $s$. Every further strictly increasing refinement preserves these properties. If the original shift-zero $m$ failed to tend to zero, compactness along a bad subsequence and convergence of $-m/a$ to zero would contradict that failure. This argument needs no single limit for the original $a$.

On paper the same selection works on $I$ for any prescribed strictly increasing $s$ with the cost bound alone. Prescribed finite sets $F_n$ with $\sum_n2^{-n}|F_n|<\infty$ permit even displacement-dependent choices within them by Tonelli. There is no pointwise supremum over unrestricted shifts or intersection over all possible sequences. With the same compensating constant,
$H^P-H=v/n_0^4$
off the common zeros. The full bound on $v$ therefore controls P on the same thinning. Fatou applied to the sum of the A exponential moments weighted by $1/[(\ell+1)(\ell+2)]$ gives a single thinning for every fixed shift, with a shift-dependent bound. This is a scalar statement.

See `80/PROOF.md` lines 96–105, `80Summable` lines 11–82, `80Selection` lines 12–58 and 84–105, `80Application` lines 12–29, `Full/README.md` lines 99–118, `O/overlap_division_target_dec24.md` lines 57–87 and `O/overlap_antiperiodic_common_dec25.md` lines 65–78.

**Refinements and flux.** Hold $x_*=x_{\rm ref}+\delta$ fixed. The two prescriptions may use different depth indices but must match spacing and numerical bare coupling. Intersect the fixed-row requirements by nested refinements and a depth diagonal eventually contained in each row. First take cutoff limits **at each fixed period**, then take period limits. A single growing-period diagonal of finite-cutoff observables would need a new uniform estimate. The extension from $J$ to $I$ repeats the selection after removing the exceptional sets for this $s$ on the open displacement interval. The printed inner-interval theorem alone would leave $[0,c)$ untreated.

For a refined pair $(m'_n,a'_n)$, `Reading` fixes the original derivative of the same shift-zero ratio with the same $\kappa$ at this $\delta$. Write $i=i_n$ for the retained exponent. Cancelling $-4\kappa V_i r\ne0$ gives $-m'_n/a'_n=e_{i0}(\delta)$. The individual coefficients may change. For positive $a'_n$ tending to a finite limit,
$\sum |m'_n|\le(\sup a'_n)\sum |e_{i_n,0}(\delta)|<\infty$.
The physical interpretation of every qualifying old A limit uses the original compactness and nondegenerate scale limit on those refinements, giving $e=0$ and $m=0$ there.

**Plateau.** Fix a nonzero entry $z$ and a spectator of integral one. Keep the old current and its reflected conjugate in the same coordinates and sum all four components in field order without subtracting the pair mean. The plateau derivative misses the spectator on the cutoff tail. The marked inverse, axial minors, source factorization, site cancellation and direct box limit $m'_n z$ still have to be supplied, together with the scale and profile limits. For the two collars, testing the same relative distribution with the mixed derivatives of $y_\nu\chi(y)$ kills the higher jets. The relative derivative sign cancels the exchange sign. Summing by rows and columns forces $(M-\widetilde M)z=0$ and leaves the common value free. The selected energy fixes it at zero. In Sprint 40, $AB=1$ and $BU+VA=0$ give $U=-AVA$ by left multiplication. The entry identity followed by the weighted cancellation transfers the direct sum to the observed Hessian. At fixed period this gives $a'_n\,z\,r'=4\kappa V_i r\lim_N\mathcal H_{i,N}$ with a positive sign, and the **iterated** limit of the Hessian vanishes.

`Inputs.selectedPlateau` and `Inputs.one` quantify over all further refinements, entries and **supplied** plateaux. The latter obtains one displacement. These conclusions can hold with no plateaux. For `Inputs.application` the entry is fixed first. For every budget sequence, almost every inner displacement and every qualifying selected thinning, `supply` must give a further increasing refinement with a nonempty plateau. The conclusion then retains a probe, its limits and absolute flux summability. The order of these quantifiers is material.

See `80/PROOF.md` lines 106–121, `Full/README.md` lines 120–133, `80Selection` lines 19–25 and 60–76, `80Plateau` lines 16–100, `80Application` lines 31–77, `Sprint40Plateau.lean` lines 23–74 and 94–117, and `40/PROOF.md` lines 233–300. For the schedule and collars see `O/overlap_schedule_symmetry_dec26.md` lines 444–466, `O/overlap_schedule_common_dec26.md` lines 48–137, `O/overlap_antiperiodic_volume_dec25.md` lines 221–258, `O/overlap_gap_application_dec27.md` lines 90–162 and `O/overlap_supercharge_algebra_dec25.md` lines 439–474.

**What would connect heat measurements.** The scalar identity $e=0$ and the magnetic Band estimate do not produce measured heat matrices. For a joint use, carry the same displacement, old normalized A law, field labels, cutoff rows and period refinements through the reflected-word construction. One possible interface is a conull $G(s,\delta)$ guaranteeing availability on every qualifying thinning, with a common further refinement for the probes and heat readings. If additional refinements are needed, the readings must persist on them. Two independently extracted subsequences need not even intersect.

More explicitly, on the resulting single Hilbert space and joint spectrum identify the measured $B_t$ with the original field between two heat factors, with $\|B_t\|\le C t^{-d}$ for $0<t\le1$ and $B_{t+s}=e^{-sH}B_t e^{-sH}$ for $t>0,s\ge0$. Compatible rational readings with the same bounds suffice for the upstream extension with constant $2^d C$. They still need identification with the regulated measurements. Vacuum invariance of the heat semigroup alone gives no Ward energy selection. The all-word Ward identities and a central projection-valued measure, if used, impose further conditions.

See `O/overlap_schedule_operators_dec26.md` lines 45–83, 428–445 and 479–483, `O/overlap_forward_cone_dec26.md` lines 290–311, `mass_gap_u06_actual_original_heat_compact_20261229/OriginalU06HeatFamily851.lean` lines 7–19, and `mass_gap_u06_u10_u11_actual_heat_Ward_RN_dec29/OriginalU06RationalHeatFamily851.lean` lines 23–31 and 99–137 and `OriginalU06ActualPVMHeat851.lean` lines 7–21.

## 5. Blocking issues for broader uses and wording ready to incorporate

I would retain the scope in `README.md` line 12. The following source obligations block stronger claims. None requires changing the conditional estimates.

* **Magnetic realization.** Supply the stationary interacting history, the common Band comparison and the downstream physical normalizations before inferring a selected-sector scalar. A shrinking shift requires Bands in the corresponding new patches. A finite reference gap establishes no physical mass gap.
* **Energy realization.** Supply the twisted estimates, fixed-period analytical limits, common trace normalization, moving-data compactness and actual Ward measurements. In particular `80WardTrace` lines 74–80 requires Ward data at every regular positive-ratio point outside the finite bad set for the given box. A generic almost-everywhere statement alone cannot be inserted there. To use only almost-everywhere Ward data one would need a version with a separate null set for the derivative identity and the physical selection, keeping the finite sets needed in the moving quotient argument. The pointwise fixed-box scope is in `O/overlap_trace_action_dec26.md` lines 84–103 and `Vacuum` lines 348–360 and 412–433. `Vacuum` lines 689–708 explicitly limit the underlying physical claims. A prescribed coupling, arbitrary preselected vacuum, infinite-volume P theory, global charge annihilation and a common heat realization remain outside the result.

For a short public summary I suggest the following text.

> The $16/25$ magnetic lower bound uses readiness and both uncompressed thresholds on one supplied Band. The kernel count is a companion result on the same data. The Lean energy selection uses the inner interval after the fixed-period cutoff limit. The extension to the full interval and the narrower magnetic windows are written refinements. The probe and heat measurements require a common physical realization on the selected refinements.

A minor clarification to `Response/SHARP.md` lines 233–237 would remove a possible ambiguity. Replace “Its value at zero is one” with “The Fourier transform of the normalized real Gaussian equals one at zero frequency.” The periodized Gaussian itself at the spatial origin has positive nonzero-frequency contributions.

## 6. Frozen inventory and checks

I walked all six tree listings and read all **41 blobs** via `git show` at the stated commit. I reconstructed the tree from the listed order, canonical Git blob bytes and modes `100644` for regular files and `40000` for directories. I also checked that Git resolves the 39-hex abbreviations of the reconstructed tree objects. The counts below cover the entire directory.

| Location | Blobs | Contents |
|---|---:|---|
| Root | 5 | `README.md`, `REPLAY.md`, `sources.json`, `declarations.tsv`, `verify.py` |
| `78/` | 3 | README, proof, source register |
| `80/` | 4 | README, proof, counterexample, source register |
| `Response/` | 4 | README, sharp estimates, endpoint script, source register |
| `Full/` | 2 | README and source register |
| `XuGap/` | 23 | Two-import entry, 13 Sprint 78 modules and 9 Sprint 80 modules |

* `XuGap/SharpMagneticReadings.lean` lines 1–2 and `sources.json` lines 4277–4285 and 4682–4883 match the two branches. I checked SHA-256 for all 635 locked sources, including 612 upstream, the direct project imports, acyclicity, reachability from the entry, and the per-file counts of 3,374 distinct textual axiom queries. The 111 local name/module pairs match `declarations.tsv` lines 2–53 and 54–112, split 52 and 59. The counts refer to axiom queries and include definitions.
* `78/SOURCES.tsv` lines 2–38, `80/SOURCES.tsv` lines 2–31, `Response/SOURCES.tsv` lines 2–58 and `Full/SOURCES.tsv` lines 2–18 contain 141 rows for 93 paths. Comparing the recorded identities at `efbafbcb5022c49b38caa9f1a00ebfb419678dd5` to the bytes at the reviewed commit gives one changed path, `mass_gap_h1_u1_progress_20261228/SCORE.md`. Its registered blob is `7a93fad7416e4272ccd6da1adb7e3537932176ab` and its reviewed blob is `1f7b76bef446776fb83117768332eb1dd26d647b`. Lines 76–77, 85 and 88 are context only. Keep the historical pin distinct. I read no replacement revision for the review.
* I matched the manifest, lock and verifier hashes in `REPLAY.md` lines 20–28. `verify.py` lines 17–22, 59–111 and 138–204 specify file checks, fresh project staging, `-j1 --trust=0`, exact expected diagnostic sets, the allowed axioms `propext`, `Classical.choice` and `Quot.sound`, and a second check after a single public import. `REPLAY.md` lines 3–18 report a Lean 4.19.0 pass. The explicit `--library` mode used there bypasses the default package revision loop at `verify.py` lines 121–135. The script checks the version string. Independent authentication of the executable, dependency build roots, run inventory, receipt and public log would require the corresponding artifacts outside this tree. My static checks make no fresh kernel claim.

### Reproduction without compilation

Run from the repository root. The script below reconstructs the package tree and checks the locked source bytes. The final command runs the exact rational checks, which passed in this review.

```sh
c=5fa31f37472214c21bc8ca203415ab587ebfae4b
p=n1/research/mass_gap_mass_flux_and_sharp_magnetic_readings_20261229
git -C . show "$c:$p"
git -C . show "$c:$p/XuGap/Sprint80Application.lean" | nl -ba
python3 -I -B -W error - "$c" "$p" <<'PY'
import hashlib, json, subprocess, sys
c, p = sys.argv[1:]
def show(path):
    return subprocess.check_output(["git", "-C", ".", "show", c + ":" + path])
def oid(kind, data):
    return hashlib.sha1(f"{kind} {len(data)}\0".encode() + data).digest()
files = {}
def tree(path):
    body = bytearray()
    for item in show(path).decode().splitlines()[2:]:
        name = item.rstrip("/")
        child = path + "/" + name
        if item.endswith("/"):
            mode, obj = "40000", tree(child)
        else:
            files[child] = show(child)
            mode, obj = "100644", oid("blob", files[child])
        body.extend(f"{mode} {name}\0".encode() + obj)
    return oid("tree", body)
assert tree(p).hex() == "68fa22e6907b39d50fbe7378f082f9b2fdcafc9d"
assert len(files) == 41
lock = json.loads(files[p + "/sources.json"])
assert len(lock) == 635
for rec in lock.values():
    assert hashlib.sha256(show(rec["path"])).hexdigest() == rec["sha256"]
print(len(files), len(lock), sum(rec["prints"] for rec in lock.values()))
PY
git -C . show "$c:$p/Response/endpoint_check.py" | python3 -I -B -W error -
```
