# From Xu's compressed estimates to a gap in invariant mass

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Li Botao, operator. OpenAI Codex GPT-6 /root,
27 December 2026 UTC. Construction input **629a0a297253c0ea3814da7724be91a3a8d4a4d6**.
Lean proof **ff20bd237c3ffebfff16614fb226c6fdb0dec04b**.

Kai Xu, [arXiv:2612.20720v2](https://arxiv.org/abs/2612.20720v2),
*The Chiral Ring and the Mass Gap in Four-Dimensional Super Yang-Mills Theory*,
§7 and Appendix E.2. Source file SYM_mass_gap_reviewed.tex, lines 151–160,
1071–1192 and 2181–2245. SHA-256
**8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66**.

[Unconditional completion standard](COMPLETION.md) · [Current score](SCORE.md) · [Replaying the separate field implication](PhysicalFields/REPLAY.md)

## 1. The two conclusions

In [LastStep](XuGap/LastStep.lean) the real variable $d$ is a positive
energy cutoff. The outputs of **sector_gap** and **sector_invariant_mass**
are, for the same cutoff,
$$
        HP_d=0,\qquad P_d\mathcal H=\mathbb C\Omega,\qquad
        p=0\quad\text{or}\quad (p^0)^2-|\mathbf p|^2\ge d^2
$$
for each point $p$ of the joint spectral support. Here $P$ is the family
of low-energy projections and $HP$ the bounded family of compressed
energies. The conclusion about the range is Xu (1.3). The last output
uses the vector spectral integral formula, the forward cone and
longitudinal boost covariance. The theorems quantify over the data
satisfying the listed assumptions. No realization for the adjoint
overlap theory is supplied by these theorems.

## 2. Energy intervals

The components $D_I$ are the real projected tensor of Xu (7.1).
Use $B(E)$ for the maximum norm of the compressions to energy $E$
and $G(E)$ for the corresponding maximum on their first derivatives.
[Ward](XuGap/Ward.lean) defines both maxima on nonempty finite
index sets and derives monotonicity of $B$ by compression.
[RealBand](XuGap/RealBand.lean) realizes the size structure of
Claude Opus 5.6's [MassGapBootstrap](../../../lean/MassGapBootstrap.lean)
on the nonnegative reals and transfers its exact inequalities to the reals.

For $E_n=e(1+2^{-n})/2$, $E_n-E_{n+1}=e\,2^{-n}/4$.
The transfer estimate at relative transfer $4^{-m}$, $m$ natural,
and the derivative estimate at radius $2^{l+2n}/e$ are the two inputs of **sector_gap**
$$
 \begin{aligned}
 B(E)&\le C(E^5 2^{-3m}+2^{2m}G(E)/E),\\
 G(E_{n+1})&\le C\,2^{4l+8n}B(E_n)^2/e^4+
                         T\,2^{-44l-40n}e^6 .
 \end{aligned}
$$
Here $C,T$ are uniform for $0<e,E\le e_0$ and $l\ge2$.
In applying the high-band sum of Appendix E.2 with growth order $m$
there, first choose $N>\max(55,2m)$ and absorb the bound
$2^{(4-N)l+(8-N)n}\le 2^{-44l-40n}$. No choice of order 48
before summation for arbitrary $m$ follows from the discrete proof.

For $E\in[e/2,e]$, the split divided by $e^5$ has coefficients
$(E/e)^5\le1$ and $e/E\le2$. Choose $2^c>2C$ and $2^t>T$,
then the induction parameters and $l$ by **exponents_exist**.
Only now require $B(e)\le 2^{-a-12l}e^5$ with its induction parameter
$a$. Existence for every positive smallness threshold suffices.
By **vanishes_real** and the comparison at $e/2$,
$$
      0\le B(e/2)/e^5\le B(E_n)/e^5\le2^{-a-12l-24n}
      \quad\Longrightarrow\quad D_I(e/2)=0
$$
in the notation of the Lean compression. This is **zero_compression**.

### 2.1. Derivation of the quadratic estimate

Input **5899848cd903abbfcd55d3388cc4ac478d4d2be4**, proof
**37aebd14a0eda5bfbdc0e8a462e07e93fb002eac**.
[Independent AI review](formal_transfer_review_dec27.md), E2–E5.

In [Transfer](XuGap/Transfer.lean) let $A,B$ be the bounded generators
on the upper and lower energy bands with lower bound $a$ and upper
bound $b$, respectively. For a block $U$ between the bands and
$0<h\le a-b$,
$$
 h\|U\|\le\|AU\|-\|UB\|\le\|AU-UB\|.
$$
In dilated coordinates $y$ the translated block has derivative
$iR(AU-UB)$ by [Resolution](XuGap/Resolution.lean). For a compact
test $f$ write $S(f)=R^4\int d^4y\,f(y)U(y)$. Then
$$
 iR(AS(f)-S(f)B)=-S(\partial_0 f),\qquad
 (Rh)^k\|S(f)\|\le R^4\|\partial_0^k f\|_1\sup_y\|U(y)\|.
$$
Write $C(k)$ for the bound on the total derivative norm over the
test components. [Intermediate](XuGap/Intermediate.lean) gives
$2C(0)R^4 B(E_n)^2$ for the two low commutator terms together.
For the high bands $(E_n,2e]$ and $(2^j e,2^{j+1}e]$, $j\ge1$,
the respective gaps are bounded below by $2^j h_n$ starting at
$j=0$, where $h_n=E_n-E_{n+1}$. Use the block bound $K e^5 2^{mj}$
with fixed growth order $m$. At $k=\max(56,2m+1)$ the majorant
is uniform in the mass-one mollifier used in
[PointLimit](XuGap/PointLimit.lean). Both commutator orders give
$$
 \sum_{\substack{j\ge0\\\mathrm{energy\ bands}}}
  2 C(k) R^4 K^2 e^{10}(Rh_n)^{-k}2^{(2m-k)j}
 \le 4 C(k) R^4 K^2 e^{10}(Rh_n)^{-k}.
$$
The point limit therefore passes through the series. With
$R=2^{l+2n}/e$, [Shrinking](XuGap/Shrinking.lean) bounds the last
expression by $4 C(k)K^2 4^k e^6 2^{-44l-40n}$.

At fixed separation $h>0$, with one block bound $M2^{mj}$, the
same calculation at $k=m+5$ bounds each entire high tail by
$2C(m+5)M/(Rh^{m+5})$ for $R\ge1$.
[FixedTransfer](XuGap/FixedTransfer.lean) proves **gap_of_resolutions**
from the tested Ward expansion, translation and growth data and
strong band exhaustions for the charge and its adjoint. This removes
the quadratic estimate and the two high-transfer limits as independent
inputs. The finite-energy smears must be genuine integrals in a physical
realization. Strict smallness, interpolation, the local Ward identities,
cyclicity, vacuum inclusion and uniqueness remain hypotheses.

### 2.2. The simple root and the interpolation estimate

Input **92e1021e962cf5cbbd181a5baaa4892b09dde6a8**, proof
**15ae542b0d897b51522b9107d360f7bad0e2242a**.
[Independent AI review](formal_multiplier_review_dec27.md), B4 and F1.
Xu §§5–7, Appendices C.1 and E.2.

For a nonzero condensate $v$, $v^2=\xi$, the two linear terms at
distance $r$ and displacement direction $w$ have coefficient
$v(e^{irt/2}+e^{-irt/2})=2v\cos(rt/2)$ where $t=k\cdot w$ is the
transfer in that direction. At unit separation
[SimpleRoot](XuGap/SimpleRoot.lean) gives
$$
  L_w(0)=2v,\qquad |L_w(k)|\ge 7|v|/4
                  \quad (|k\cdot w|\le1).
$$
The inverse is smooth at these points. For a real linear functional
$w$ including patch dilation, its derivative bound of order $j$
on $|w(k)|<1$ is $C_j\|w\|^j$, with $C_j$ independent of $w$.
Section 2.8 removes the linear term at this fixed separation.

For the translated compression $A(x)$ of a component $D_I$ take
the Schwartz kernel $f$ of [TransferKernel](XuGap/TransferKernel.lean).
Its integral is one and its multiplier at phase $e^{ik\cdot x}$
equals one on $|k|\le1$ and zero on $|k|\ge2$. Put
$\tau=E4^{-m}$ and $R=1/\tau$. Use the integral
$\int d^4x\,f(x)A(Rx)$. The difference with radius $4R$ has
multiplier supported in $\tau/4\le|k|\le2\tau$.
Assume its squared norm is bounded by $K^2E^7\tau^3$.

In [ZeroTransfer](XuGap/ZeroTransfer.lean) a translated bounded
primitive $U$ in a direction $v$ of the divergence (7.1) gives
$$
 \left\|\int d^4x\,f(x)(\partial_v U)(Rx)\right\|
 \le \frac{\|\partial_v f\|_1}{R}\sup_x\|U(x)\|.
$$
At fixed $E$ this removes the innermost term of the telescoping
sum. [Interpolation](XuGap/Interpolation.lean) bounds the
complement by the four coordinate derivatives. Thus
[ShellSplit](XuGap/ShellSplit.lean) proves
$$
 \begin{aligned}
 B(E)&\le K E^5\sum_{\substack{j\ge m\\\mathrm{transfer\ shells}}}2^{-3j}
       +4 R G(E)\int d^4x\, |f(x)|\|x\|_\infty \\
     &=\tfrac87 K E^5 2^{-3m}
       +4\,2^{2m}G(E)E^{-1}\int d^4x\,|f(x)|\|x\|_\infty .
 \end{aligned}
$$
This proves the split of §2 by a first-moment estimate for the
whole complement. [TensorGap](XuGap/TensorGap.lean) propagates the
derivatives from the origin by translation and composes both
conclusions of §1 in **gap_of_tensor_shells**. The shell estimate,
the divergence, strict smallness, the smeared Ward and spectral
data and the vacuum hypotheses still enter the theorem.

### 2.3. Both Weyl charges on the common domain

Input **ec6afd574ccb3303fb5f8732182aadd37d60c484**, proof
**407c6652be56cfe2f5d3a38adaa512dbc9b77750**.
[Independent AI review](formal_charge_review_dec27.md), A3.
Xu §3 and Appendix C.1.

For the two Weyl components $Q_\alpha$ with adjoints on the same
invariant dense subspace, [Superalgebra](XuGap/Superalgebra.lean)
takes the three anticommutators and momentum commutation relations
of §3 as hypotheses. The diagonal mixed entries are $2(H+P_3)$ and
$2(H-P_3)$, where $P_3$ is the third lower spatial component. Hence
for every domain vector $\psi$,
$$
 \sum_{\substack{\alpha\in\{1,2\}\\\mathrm{Weyl\ components}}}
 \big(\|Q_\alpha\psi\|^2+\|Q_\alpha^\dagger\psi\|^2\big)
 =4\operatorname{Re}\langle\psi,H\psi\rangle .
$$
This proves positivity and annihilation of zero-energy vectors.
Write $A$ for any of the four operators. For $P_E\psi=\psi$ and $F>E$
the low and high spectral inequalities for $H$ give
$$
 F^n\|(1-P_F)A\psi\|\le\|(1-P_F)A H^n\psi\|
       \le 4\sqrt E\, E^n\|\psi\| .
$$
[ChargeSpectrum](XuGap/ChargeSpectrum.lean) lets $n$ tend to infinity
and then uses right continuity at $E$. Thus $P_E A\psi=A\psi$.
[ChargeBounds](XuGap/ChargeBounds.lean) proves
$$
 \|A P_E\|\le2\sqrt E,\qquad
 (A P_E)^\dagger=A^\dagger P_E,\qquad
 \|(A P_E)U-zU(A P_F)\|\le2(\sqrt E+\sqrt F)\|U\|
$$
for any bounded block $U$, $|z|\le1$, with $E,F$ now in either order.
For a variation of a field the input is the corresponding form identity.

### 2.4. Scaled smearing and transfer patches

Proof **25f52d22d1f5178fa8ba486f0017b4e08d7a6631**.
[Independent AI review](formal_units_review_dec27.md), C1.
Xu §6 and Appendix C.1.

For the field compression $D(E)$ at the origin assume the bounds
$CE^\Delta$ below unit energy and $C(1+E)^m$ above. For an integer
$p\ge\Delta\ge0$ and $r\ge1$, [ScaledField](XuGap/ScaledField.lean)
proves
$$
 r^\Delta\|D(L/r)\|\le
 \begin{cases} C L^\Delta & 0<L\le r,\\
 C r^\Delta(1+L/r)^m & L\ge r
 \end{cases}
 \le C(1+L)^{p+m}.
$$
For intervals $I_j=[j,j+1)$, $I_k=[k,k+1)$ of the dilated Hamiltonian
$rH$, use $L=1+j+k$. Restrict the time generators $A,B$ to these
intervals and extend each by its midpoint on the complement. Each
deviation from its midpoint has norm at most $1/2$. A translated
block $U$ has time derivative $i(AU-UB)$. Thus
$$
 (|j-k|-1)\|U\|\le\|AU-UB\|.
$$
[SchwartzBlock](XuGap/SchwartzBlock.lean) integrates this derivative
by parts in a smear. If $|j-k|\ge2$, then
$1+|j-k|\le3(|j-k|-1)$. For closer intervals use the test directly.
For the dilated field $A_r(x)=r^\Delta A(rx)$,
[UnitBlocks](XuGap/UnitBlocks.lean) and **FieldGrowth.unit_blocks**
give, at every nonnegative integer order $N$,
$$
 \|P_{I_j} A_r(f)P_{I_k}\|
 \le 3^N C\,2^{p+m}\,\mathrm{weightIntegral}(\nu)
       \frac{(1+j+k)^{p+m}}{(1+|j-k|)^N}p_N(f).
$$
Here $\nu$ is the integration measure on time or spacetime.
The continuous seminorm $p_N$ is **blockTest**. It controls the
integrals of the absolute values of $f$ and its $N$th time derivative
with the common integrable weight in **weightIntegral**.

For a real linear map $L$ on momentum space and Schwartz profile $g$,
[TransferPatch](XuGap/TransferPatch.lean) gives
$$
 \int d^4x\,(\mathcal F^{-1}g)(x)
     \exp(i\langle-2\pi L^*x,k\rangle)=g(Lk).
$$
Keeping the integral in these coordinates bounds the cost by
$\|\mathcal F^{-1}g\|_1$ times the uniform block bound, even for
singular $L$. For a smooth compact cutoff $\chi$, a linear component
$h$ and scale $\tau>0$, the derivative profile $\chi h$ costs the
additional factor $\tau$ on the whole shell. The quotient $\chi/h$
costs $\tau^{-1}$ on patches with $h$ nonzero on the closed support.
The one-field growth and translated operator data remain inputs.
The separated product estimate requires C2.

### 2.5. The anomaly multiplet and the two charge conventions

Input **2124a3699a315819db620ec1f8b206a2daa53090**, proof
**c0d9d30c28be031d4486aea439604f3c36385971**.
[Independent AI review](formal_descent_review_dec27.md), A4.
Xu §§3–4 and Appendix B.1.

Apply every field to the same arbitrary real compact smooth test.
In [GradedVariation](XuGap/GradedVariation.lean), for a homogeneous
operand $X$ of parity $p$, an odd charge $A$ acts by
$AX-(-1)^p XA$. In the second variation the parity changes.
[WeylActions](XuGap/WeylActions.lean) proves that in the physical
convention the chiral derivative is
$$
 \partial_{\alpha\dot\beta}X
   =\tfrac i2\bar Q_{\dot\beta}(Q_\alpha X),\qquad
 [P_{\alpha\dot\beta},X]=-i\partial_{\alpha\dot\beta}X .
$$
Rotate both odd actions by $e^{i\pi/4}$. Its square is $i$,
so their mixed anticommutator is $2\partial_{\alpha\dot\beta}$.
The spin frames are conjugate. Use $q=\bar Q_-$, $q'=\bar Q_+$ in
this convention. Write $j_\alpha=J_{\alpha+}$, $l_\alpha=J_{\alpha-}$
for the two columns of the real current.

[Anomaly](XuGap/Anomaly.lean) assumes the first component constraint
$qj_\alpha-q'l_\alpha=Q_\alpha X_{\rm an}$ with
$X_{\rm an}=c_X S$ up to a scalar and $c_X\ne0$. The scalar already
includes the test integral. Taking adjoints **before** the common
phase gives the conjugate constraint. Apply $q'$ and $q$ in turn.
Chirality, nilpotence and the mixed bracket give
$$
  q q' J_{\alpha\dot\beta}=-2 c_X\partial_{\alpha\dot\beta}S,
  \qquad a_{\alpha\dot\beta}=-\frac{q'J_{\alpha\dot\beta}}{2c_X},
  \qquad q a_{\alpha\dot\beta}=\partial_{\alpha\dot\beta}S .
$$
With $d_\alpha=\partial_{\alpha-}$ and $c_1=-1/(2c_X)$,
[FirstDescent](XuGap/FirstDescent.lean) proves
$$
 d_\alpha a_\mu-\partial_\mu a_{\alpha-}
    =q\big(\tfrac12 Q_\alpha a_\mu-c_1\partial_\mu j_\alpha\big).
$$
[CurlPrimitive](XuGap/CurlPrimitive.lean) antisymmetrizes the
two-minus primitive and gives all sixteen ordered pairs.
For the two-plus curl $C$ its closure is proved. The physical
identity $C=qB_*$ enters as Xu's §4 input. The calculation is
on common-domain smears. Construction of the distributions and
short-distance matching of the primitive remain separate.

### 2.6. A point primitive for the left rotation

Input **826c17c2495386efd750c3bf33dc5e4d58c69d0a**, proof
**b98f09ae0c3305bb492df78196841c7c7a6e791a**.
[Independent AI review](formal_rotation_review_dec27.md), B5.
Xu §5 and Appendix B.1.

[PointMultiplet](XuGap/PointMultiplet.lean) applies §2.5 separately
to the two parities at each real test. Assume these smears detect
point fields and intertwine the two charge actions and translations.
For $p_\alpha=\partial_{\alpha+}$ put
$\widetilde a_\alpha=q'j_\alpha$,
$A_{\alpha\beta}=Q_\beta\widetilde a_\alpha$ and
$v_0=d^\alpha j_\alpha-p^\alpha l_\alpha$.
[RotationAlgebra](XuGap/RotationAlgebra.lean) gives, modulo the
image of $q$,
$$
 d^\gamma A_{\alpha\gamma}\equiv p_\alpha v_0,\qquad
 p^\alpha A_{\alpha\gamma}\equiv 2d_\gamma(-2c_X B_*).
$$
The last factor restores the normalization of $\widetilde a$.
In [RotationBlocks](XuGap/RotationBlocks.lean) the symmetric mixed
block before trace subtraction has antisymmetric part
$v_0\varepsilon/4$. Its contraction with both mixed metric blocks
gives $v_0$. Subtracting the trace changes $1/4$ to $-3/4$.

For traceless $M$ the velocities are $\xi_1=Mz$, $\xi_2=My$
on the two coordinate columns. Use only the derivatives of the
cutoff $f$, supported off its constant central region.
[RotationFlux](XuGap/RotationFlux.lean) computes the flux with
both velocities and all four blocks. Modulo $q$ it reduces to
$$
   \int \xi_1^t(A\varepsilon\, df-v_0\,pf).
$$
[RotationTests](XuGap/RotationTests.lean) writes
$\xi_1=\varepsilon\,pg$ with $g=(z^2\xi_1^1-z^1\xi_1^2)/2$,
where the superscripts label components. Apply the two differentiated
identities to $g\,pf$ and $g\,df$. The mixed derivatives cancel by
commutation and the two remaining Hessians by antisymmetry.
[RotationHomotopy](XuGap/RotationHomotopy.lean) takes values in the
quotient of admissible shell families by the range of their charge.
Vanishing there gives one primitive for the entire shrinking family.

Insert a closed point field $O$ at the center. Assume the rotation
and supersymmetry Ward identities and a Wilson truncation of the
primitive beside $O$ in one fixed finite-dimensional space.
[RotationCollision](XuGap/RotationCollision.lean) transfers the
charge to the spectators. Thus the varied remainder tends to zero
on every separated probe. The finite-dimensional image of the
truncation is closed in the product of the probe spaces. Separation
then gives exactness as a point field. Using the §4 input
$\Phi_0-\xi 1=qY$ and $qU_{0,\alpha+}=p_\alpha\Phi_0$,
$$
  q(U_{0,\alpha+}-p_\alpha Y)=0,\qquad
  U_{0,\alpha+}=p_\alpha Y+q Z_\alpha .
$$
The second assertion uses the nonzero left Cartan weight of
each component. This proof requires the stated smearing, shell,
Ward, covariance and Wilson data. The angular and radial finite
parts are a separate step.

### 2.7. Unit separation with a common finite part

Input **0d9f05203b3f9541830535dd9acb488aef6368af**, proof
**b6c40a40de645acaf3d8a315d1b5b12132930512**.
[Independent AI review](formal_finite_review_dec27.md), B6.
Xu §5 and Appendix B.3, lines 884–954 and 1606–1702.

For $t=-\log r$ let $F$ extend the ordinary limit at positive
infinity on scalar functions. [FinitePart](XuGap/FinitePart.lean)
constructs such a complex linear extension. Testing against the
continuous dual gives a unique value on a finite sum of local
coefficients plus a convergent remainder. Write $A(t)$ for a word
on the fixed spatial ray and $\mathcal R(t)$ for its remainder
in the energy-weighted norm. [WilsonWord](XuGap/WilsonWord.lean)
uses local integrability and the eventual bound
$\|\mathcal R(t)\|\le C e^{-\delta t}$ with $\delta>0$ to obtain
$$
 F\left(\int_0^t A(u)\,du\right)
 =
 \sum_{\substack{\ell\\\mathrm{Wilson\ terms}}}
 F\left(\int_0^t c_\ell(u)\,du\right)\mathcal O_\ell
      +\int_0^\infty\mathcal R(u)\,du .
$$
[WilsonOperations](XuGap/WilsonOperations.lean) passes continuous
linear actions and locality tests through this value. For the
radial primitives $V,Z'$ of displacement,
[RadialDescent](XuGap/RadialDescent.lean) integrates
$dU_n/dt=-(\partial_n V+qZ')$. The sign of both integrated terms
in $U_n(1)$ is positive. The endpoint at separation one is $t=0$.

On the finite Euclidean angular expansion let $d$ be the transpose
of the differential, from the one-form dual to the mean-zero
scalar dual. Let $\mathrm{ev}(w)$ be evaluation in the latter.
[AngularLift](XuGap/AngularLift.lean) evaluates any linear functional
annihilating the image of $d$ on a smooth arc. Its derivative is
zero, hence its value is constant, and averaging gives zero. Thus
$$
   \mathrm{ev}(w)\in\operatorname{ran}d,\qquad
   d b=\mathrm{ev}(w),\qquad b\in(\ker d)^\perp .
$$
The solution $b$ is unique. If a stabilizer and its adjoint both
intertwine $d$, the stabilizer preserves $(\ker d)^\perp$ and fixes
$b$. This applies to a complexified boost without assuming it unitary.
[AngularTests](XuGap/AngularTests.lean) uses the angular equation
tested before taking the finite part. There is no estimate of a
differentiated remainder. [AngularMotion](XuGap/AngularMotion.lean)
uses the same $b$ for every null direction at fixed $w$.
[DirectionalMatch](XuGap/DirectionalMatch.lean) uses equality of the
finite local sums on the spatial ray.

For the mean use [DottedSpin](XuGap/DottedSpin.lean) to project
the scalar primitive in one frame and rotate it. The components
above the fundamental have Casimir eigenvalues
$(k+3/2)(k+5/2)$ for nonnegative integers $k$.
[PointSelection](XuGap/PointSelection.lean) applies §2.6 to the
two mean entries before contraction. For a primitive $X$ with
$qX$ of weight $3/2$, write $B(t)$ for the boost at rapidity $t$.
Then $qB(t)X=e^{2t}qX$. To remove each weight $k\ne2$ from
a finite boost orbit, [BoostSelection](XuGap/BoostSelection.lean)
replaces $X$ by
$$
                \frac{B(1)X-e^k X}{e^2-e^k}.
$$
The charge image is unchanged, also under the final even projection.
[CollisionDescent](XuGap/CollisionDescent.lean) combines these steps.
[TwoSiteWeights](XuGap/TwoSiteWeights.lean) adds the weights
$2+0=0+2=1/2+3/2=3/2+1/2$ on the four ordered terms.
[UnitPrimitive](XuGap/UnitPrimitive.lean) preserves the vanishing
of the compactly smeared spacelike commutator tests and gives
polynomial bounds from the weighted cutoff maps.

[UnitSeparation](XuGap/UnitSeparation.lean) fixes one linear map
$K_w$ before choosing $z$. [CollisionDescent.initial](XuGap/Initial.lean)
gives, for $n=uz$ perpendicular to the spatial direction $w$,
$$
       U_n(1)=\partial_n K_w(z)+qZ_{w,n}+\partial_n Y_>(z,z'),
       \qquad B(t)Z_{w,n}=e^{2t}Z_{w,n}.
$$
Here $Z_{w,n}$ is even and passes the specified locality tests.
The result assumes the scalar relation, rotation and smearing
data of §2.6, the finite tensor and harmonic representation data,
tested separated motion, a common Wilson expansion with its
weighted bounds, and compatibility of the indicated actions on
the selected fields. Section 2.8 derives the two radial motions on tested
products and identifies the remaining analytic inputs.

### 2.8. Displacement of the two fluctuations

Input **8e185752a17cdf53740f5d277fb5f648d1a7b234**, proof
**5468978dda198b6833a68a355bcc4b7df047a450**.
[Independent AI review](formal_motion_review_dec27.md), B7.
Xu §5 and Appendix B.2, with the common finite part of Appendix B.3.

For the physical dotted charge $Q$ of §2.5,
[PairedDescent](XuGap/PairedDescent.lean) realizes the algebra of
[ChiralRootDescent](../../../lean/ChiralRootDescent.lean) on pairs
of common-domain operators. On a pair $(A,B)$, parity interchanges
the entries and
$$
 q(A,B)=e^{i\pi/4}(QA-BQ,AQ-QB).
$$
On $(A,A)$ the first entry is the phased commutator and on
$(A,-A)$ it is the phased anticommutator.
[DirectionalSite](XuGap/DirectionalSite.lean) contracts the first
and second descents on each real smear for both bispinor directions.
For the two sites $x=X+rw/2$, $y=X-rw/2$ write $\sigma=S-v$
and use $a_x=a_n(x)$, $e_x=a_w(x)$, $b_x=b_{wn}(x)$ and likewise
at $y$. [SeparatedSite](XuGap/SeparatedSite.lean) gives
$$
 U=a_xS_y+S_xa_y,\qquad qU=\partial_n(S_xS_y),\qquad
 W=U-v(a_x+a_y)=a_x\sigma_y+\sigma_xa_y .
$$
For the displacement of $y$ alone along positive $w$,
[RelativeMotion](XuGap/RelativeMotion.lean) gives
$$
 a_x\partial_w\sigma_y+\sigma_x\partial_w a_y
     =\partial_n(\sigma_x e_y)+q(\sigma_x b_y-a_x e_y).
$$
Subtract twice this equation from the simultaneous displacement.
[TestMotion](XuGap/TestMotion.lean) differentiates the two ordered
products on the test functions. In $t=\log r$ the velocities are
$\pm rw/2$. [SmearedPair](XuGap/SmearedPair.lean) gives
$$
 \begin{aligned}
 N_r&=\tfrac r2(e_x\sigma_y-\sigma_x e_y),\\
 M_r&=\tfrac r2(b_x\sigma_y-\sigma_x b_y+e_xa_y+a_xe_y),\\
 \frac{dW}{dt}&=\partial_n N_r+qM_r .
 \end{aligned}
$$
Only the two ordered products of $N_r$ and the four of $M_r$
require compatibility of the weighted reads with their actions.
No term with $b$ alone occurs.

[InnerMotion](XuGap/InnerMotion.lean) uses the uncentered
products in $t=-\log r$. On both rays
[MotionLimit](XuGap/MotionLimit.lean) passes the integrated
identity through the point limit on each finite interval.
[RayGradient](XuGap/RayGradient.lean) keeps the spinor dependence
of the integrated $N$ linear via the individual displacement
components. For each smooth compact transfer test,
[OffsetTransfer](XuGap/OffsetTransfer.lean) shifts its inverse
Fourier kernel by the spatial offset divided by $2\pi$ in
the coordinates of §2.4.
[RootTest](XuGap/RootTest.lean) obtains multiplication on tests
by $L_w(k)=2v\cos(k\cdot w/2)$, and division on the support in
§2.2. This uses no density of a spectral measure.
[TransferIdentity](XuGap/TransferIdentity.lean) and
[CollisionDescent.main_identity](XuGap/MainIdentity.lean)
give for every $R\ge1$
$$
 L_w(k)a_n
 =\partial_n\left(K_w+\int_1^R N_r\,\frac{dr}{r}\right)
  +q\left(Z_{w,n}+\int_1^R M_r\,\frac{dr}{r}\right)
  +\partial_n Y_>-W_R .
$$
The compact transfer convolution belongs to the outgoing reads
in $H$, including the derivative and charge maps. The lift into
$E$ retains the unfiltered primitives. Locality and boost weight
two apply to $Z_{w,n}$ in $E$ before convolution.

The hypotheses include the inputs of §2.7 on the collision and
angular part, a common weighted realization of the smears with the
individual site equations, test continuity, translation covariance,
domination and point convergence on finite intervals, agreement at
unit separation, and the two translated single-field reads. The
algebraic site equations follow from the anomaly multiplet and
special curl for each smear. Realizing the families and their
bounds from the continuum inputs, including locality in C2 and a
common family of transfer tests for H1, remains open.

### 2.9. Odd fields in a spatial momentum box

Proof **52cad1275d63d50567cce6e0b7f21cef36e25de5**.
[Independent AI review](formal_box_review_dec27.md), C3.
Xu Appendix C.2, first estimate.

For input energy at most $L$, take the finitely many unit intervals
of §2.4 meeting that band and restrict the last one if necessary.
For a fixed compact smooth time smear and growth degree $m$,
[BandColumns](XuGap/BandColumns.lean) uses $m+2$ derivatives.
For input interval $k$ and output interval $j$,
$$
 \frac{(1+j+k)^m}{(1+|j-k|)^{m+2}}
 \le\frac{(1+2k)^m(1+k)^2}{(1+j)^2}
 \le 2(1+2k)^m(1+k)^2
       \left(\frac1{1+j}-\frac1{2+j}\right).
$$
Summing and taking the strong output limit gives bounds $M,N$
for the time-smeared odd field $A_x$ and its adjoint $A_x^\dagger$
on the input band, respectively. Both outputs run over the full
Hilbert space.

For a vector $v$ in the input band and a spatial kernel $f$,
put $U(x)=f(x)A_xv$ and $V(x)=\overline{f(x)}A_x^\dagger v$.
The inner product is linear in its second argument.
[OddAnticommutator](XuGap/OddAnticommutator.lean) gives
$$
 \begin{aligned}
 \left\|\int U\right\|^2+\left\|\int V\right\|^2
 &=\int d^3x\,d^3y\,
      \big(\langle U(x),U(y)\rangle+\langle V(y),V(x)\rangle\big)\\
 &=\int d^3x\,d^3y\,\overline{f(x)}f(y)
       \langle v,\{A_x^\dagger,A_y\}v\rangle .
 \end{aligned}
$$
The second line denotes the two forms in the first. Assume their
anticommutator vanishes for $|y-x|>R$. Inside this radius its
absolute value on $v$ is bounded by $(M^2+N^2)\|v\|^2$.
Use $2|f(x)f(y)|\le |f(x)|^2+|f(y)|^2$ and integrate the two
terms in opposite orders. With $B_R$ the closed spatial ball,
[SpatialRange](XuGap/SpatialRange.lean) and
[OddBand](XuGap/OddBand.lean) give
$$
 \left\|\int U\right\|^2
 \le (M^2+N^2)\|v\|^2\,\mathrm{vol}(B_R)\|f\|_2^2 .
$$

For positive widths $b_i$ and center $p$, let $b$ act diagonally
in the three spatial directions. [SpatialDilation](XuGap/SpatialDilation.lean)
and [SpatialBox](XuGap/SpatialBox.lean) take $g$ to be the inverse
Fourier transform of a smooth bump equal to one on the ball of
radius $2/(2\pi)$ and zero outside radius $3/(2\pi)$. Thus
$$
 \begin{aligned}
 f(x)&=\det(b)\,g(bx)e^{-i\langle x,p\rangle},&
 \|f\|_2^2&=b_1b_2b_3\|g\|_2^2,\\
 \int d^3x\,f(x)e^{i\langle x,k\rangle}
   &=\widehat g\!\left(-\frac{b^{-1}(k-p)}{2\pi}\right).
 \end{aligned}
$$
The last value is one when all three $|k_i-p_i|\le b_i$
and zero if any $|k_i-p_i|\ge3b_i$.

[ShortTime](XuGap/ShortTime.lean) removes the time smear directly.
Choose a nonnegative smooth probability density supported in
$[-r,r]$ with $4Lr\le1$. For the two time translations $u(t),v(t)$
on the band, each generator has norm at most $L$. For a bounded
operator $B$ let $T(B)$ be the average of $u(t)Bv(t)$. Then
$$
 \|u(t)Bv(t)-B\|\le2L|t|\,\|B\|,\qquad
 \|B-T(B)\|\le\tfrac12\|B\|,\qquad
 \|B\|\le2\|T(B)\|.
$$
For the unsmeared two-sided band compression $D(x)$, assume
$T(D(x))=P_L A_x P_L$ at each spatial point. The continuous
linear map $T$ passes through the spatial integral. Only now
apply the left contraction $P_L$. [odd_momentum_box](XuGap/OddBox.lean)
gives
$$
 \left\|\int d^3x\,f(x)D(x)\right\|
 \le 2\sqrt{(M^2+N^2)\mathrm{vol}(B_R)}\,\|g\|_2
           \sqrt{b_1b_2b_3}.
$$
The unit block bounds, strong resolution, continuity, the
spacelike form identity and translated compression data are
inputs to this step. H1 still requires their common realization.

### 2.10. Equal-time products at separated sites

Proof **57829a674f89e696ec7419e7c3365954d7c9876a**.
[Independent AI review](formal_products_review_dec27.md), C2.
Xu Appendix C.1, separated product estimate.

For the unit energy intervals $I_j=[j,j+1)$ and a smooth vector $u$,
[EnergyDomain](XuGap/EnergyDomain.lean) uses
$$
 p_r(u)=\sup_{j\ge0}(1+j)^r\|P_{I_j}u\|.
$$
With growth degree $m$ and time test $f$,
[EnergyBlocks](XuGap/EnergyBlocks.lean) applies §2.4 with
$r+m+2$ derivatives. The bound for each output interval sums
over **all** input intervals. The factor left in interval $k$ is
bounded by
$$
 \frac{1}{(1+k)^2}
 \le 2\left(\frac1{1+k}-\frac1{2+k}\right).
$$
Thus $p_r(A(f)u)$ is bounded by $p_{r+m+2}(u)$ times the test
seminorm and a constant independent of the unit system.

Let $\chi$ be the smooth frequency cutoff equal to one on $[-1,1]$
and zero outside $(-2,2)$. [TimeFrequency](XuGap/TimeFrequency.lean)
chooses the kernel $h$ with
$$
 \int dt\,K h(Kt)e^{it(E'-E)}=\chi((E'-E)/K),\qquad K>0 .
$$
Here $E'$ is output energy and $E$ input energy.
[TimeShell](XuGap/TimeShell.lean) splits $\chi(z/2)-\chi(z)$
into smooth positive and negative transfer shells, supported in
$[1,4]$ and $[-4,-1]$. [TimeWaves](XuGap/TimeWaves.lean)
approximates the two interval time groups separately by finite
spectral sums. This gives the one-field support rule without
assuming a measure of bounded variation in two energies.

For any ordered list of distinct sites let $W_K$ be the product
with kernel $K h(Kt)$ in every slot. Telescope $W_{2K}-W_K$
one slot at a time. Let $b$ be a fixed compact time window equal
to one near zero, chosen inside the spacelike margin.
[TimeTail](XuGap/TimeTail.lean) and [LocalSmear](XuGap/LocalSmear.lean)
show, for any of the kernels $f$ in this expansion, that
$$
 K^d p_r\big(A((1-b)Kf(K\,\cdot))u\big)
 \le C_{r,d,f,b}\,p_{r+m+2}(u),\qquad K\ge1 .
$$
The input order is independent of $d$. This absorbs every
polynomial factor from the other slots. Window **every** kernel,
commute the shell by graded locality, then restore all kernels
in the exchanged order. For external energies below $n$ and
$K\ge n$, the positive shell at the far left would require
$E'\ge K$ and the negative shell at the far right would require
$E\ge K$. Both full products vanish.
[HighFactor](XuGap/HighFactor.lean) and
[TimeTelescope](XuGap/TimeTelescope.lean) leave only the rapidly
decaying errors. No intermediate cutoff occurs.

Take $n=\lfloor L\rfloor+1$ for energy cutoff $L\ge0$ and
$N=\lfloor\log_2(n+1)\rfloor+1$. Then $n\le2^N\le2(1+n)$.
For $W_K$ compressed at the two ends, [SeparatedBound](XuGap/SeparatedBound.lean)
and [EqualTime](XuGap/EqualTime.lean) give a limit $U$ with
$$
 \|W_{2^{N+k}}-U\|\le M(1+n)^r 2^{-k},
 \qquad \|P U\|\le 2^r M(1+L)^r,\qquad \|P\|\le1 .
$$
The constants precede the choice of unit system, cutoff and
external contractions.

For normalized time averages assume the one-field translated block
identity and the same bounds and locality in a common reduced
window. [TimeRegularization](XuGap/TimeRegularization.lean) and
[TimeApproximation](XuGap/TimeApproximation.lean) keep either
regularizer fixed and remove the other at cost of its absolute
first moment and one extra energy power. [TimeProduct](XuGap/TimeProduct.lean)
does this through the product before compression. First fix $k$ to
control both tails, then send the first moments to zero at each site.
[CompactProduct](XuGap/CompactProduct.lean) supplies compact smooth
probability kernels of shrinking radii. Their compressed products
converge in operator norm to $U$ at each fixed cutoff and unit system.
The common smooth domain, strong resolutions, time group data and
spacelike form of locality are inputs. Section 2.19 fixes a sector. H1 still
requires these products to be realized in it.

### 2.11. Boosts and the zero-transfer term

Proof **3bc10610386feb6aba0e2959893f00210db9c434**.
[Independent AI review](formal_boost_review_dec27.md), C4.
Xu §6 and Appendix C.2.

In a frame adapted to the expanding direction, [BoostGeometry](XuGap/BoostGeometry.lean)
uses $0<E\le1$, rapidity $\log(1/E)$ and the transformed coordinates
$$
 p'{}^0+p'{}^3=(p^0+p^3)/E,\qquad
 p'{}^0-p'{}^3=E(p^0-p^3).
$$
For $|p^3|\le p^0\le E$ this gives $0\le p'{}^0\le1$.
For transfer $|k|\le R\tau$ the three spatial widths are
$R\tau,R\tau,R\tau/E$. Here $R$ is the outer support radius
of a fixed test $\chi$ and $\tau>0$ is its dilation.
[BoostPatch](XuGap/BoostPatch.lean) inserts this spatial box in
the mixed translation orbit. On each finite spectral sum the box
multiplier is one wherever $\chi(k/\tau)$ is nonzero.
[WavePlateau](XuGap/WavePlateau.lean) passes to the limit first
in the spatial integral, then in the four-dimensional integral.
The input is a uniformly bounded plane-wave approximation of the
orbit. No absolute sum of the spectral coefficients is needed.

For boost weight $j$, let $C$ include the odd constant of §2.9,
the inverse kernel's integral norm and $R^{3/2}$.
[OddBoost](XuGap/OddBoost.lean) gives
$$
 \|A_\tau(\chi)\|\le C E^j\sqrt{\tau^2\,\tau/E}
               = C E^{j+1}(\tau/E)^{3/2}.
$$
All fields here are compressed to the external energy band.
For an even field [InnerBoost](XuGap/InnerBoost.lean) intertwines
each charge separately on each side of the boosted field. This gives
weight $j+1/2$ for both inner variations. [BandActions](XuGap/BandActions.lean)
keeps the two orderings with their descent phase, yielding
$2\partial_n A$. Each outer variation costs at most $4\sqrt E$.
On a patch avoiding the zero of the transfer pairing with $n$,
take $d(k)\langle k,n\rangle=\chi(k)$. [KernelDivision](XuGap/KernelDivision.lean)
and [ShellDerivative](XuGap/ShellDerivative.lean) differentiate
the inverse kernel and integrate by parts, giving
$$
 (\partial_n A)_\tau(d)=i\tau A_\tau(\chi),\qquad
 \|A_\tau(\chi)\|
 \le\frac{2\cdot4\sqrt E}{2\tau}\,
      C E^{j+1/2+1}(\tau/E)^{3/2}
 =4C E^{j+1}\sqrt{\tau/E}.
$$
Here $C$ uses $d$ and the maximum of the two odd costs.
The pairing in the Fourier coordinates is Euclidean.

For a spinor coordinate $z\in\mathbb C$ the frame
$(1,z),(-\bar z,1)$ has determinant $1+|z|^2$.
[SpinWeight](XuGap/SpinWeight.lean) takes the undotted and
conjugate dotted powers of the expanding line. The weight is
$j_1+j_2$ at spins $(j_1,j_2)$. [NullChart](XuGap/NullChart.lean)
uses the corresponding future null direction
$$
 n=\frac{(1+|z|^2,2\Re z,-2\Im z,1-|z|^2)}{1+|z|^2}.
$$
Every nonzero transfer admits a nonempty open set of such directions.
A linear functional vanishing on their extremal components yields
a polynomial vanishing on $(z,\bar z)$ there. Restrict to real
lines in the open set and continue the line parameter to $i$ to
obtain independent arguments. [ExtremalSpan](XuGap/ExtremalSpan.lean)
thus gives $(2j_1+1)(2j_2+1)$ samples. Use a finite cover of the
test support, keeping all corresponding pairings nonzero on each
patch. For the resulting bumps $b_i$, [Subdivision](XuGap/Subdivision.lean)
uses the weights $b_i\prod_{\ell<i}(1-b_\ell)$ in cover order.
[AngularBoost](XuGap/AngularBoost.lean) places the final constants
outside the choice of energy and transfer. For separated products
one uses only individual estimates with boosts fixing the offsets.

To remove zero transfer, [VacuumHull](XuGap/VacuumHull.lean)
takes the closed real convex hull of translates of a centered
vector. Its unique minimum-norm vector is invariant and centered,
hence zero. Suppose that for every fixed offset the matrix
coefficient along a spatial ray eventually stays in the closed
disc of radius $M$ about a scalar $z$. The same is true of
each finite convex combination. Approximating zero gives $|z|\le M$.

[CenteredLocal](XuGap/CenteredLocal.lean) commutes a compact
spacetime smear through a local word on the vacuum far along this
ray. The graded adjoint acts on the fixed smooth bra.
[PointForm](XuGap/PointForm.lean) bounds the two full interval sums
by $4C p_{m+2}(u)p_{m+2}(v)$ for growth degree $m$, energy seminorms
$p$ and smooth external vectors $u,v$. This extends the disc
estimate to limits of local kets and Schwartz kernels.

Use the cutoff of [TransferBand](XuGap/TransferBand.lean) at
$\tau_i=E4^{-i}$ for nonnegative integers $i$. It equals one
on the full external transfer range at $i=0$. Consecutive differences
are the annular tests. For a bound $CE^{j+1}(\tau/E)^q$ with $q>0$,
the low cutoffs converge in norm uniformly in translations.
[ShiftLimit](XuGap/ShiftLimit.lean) uses translation continuity of
the inverse kernel in $L^1$ to make the limit constant. The disc
estimate forces every matrix element of this constant to vanish.
[CenteredBoost](XuGap/CenteredBoost.lean) concludes
$$
 \|A(0)\|\le \frac{C E^{j+1}}{1-4^{-q}},\qquad
 q=\frac32\ \text{for odd fields},\qquad q=\frac12\ \text{for even fields}.
$$
The spectral realizations, covariance, energy domain, local density
and vacuum hypotheses enter explicitly. H1 must realize them together
on the sector of §2.19. The strict timelike estimate belongs to C5.

### 2.12. Timelike vectors created from the vacuum

[Proof input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/e7b191dab83619608d1c5efc12123b379880a64e).
[Independent AI review](formal_timelike_review_dec27.md), C5.
For the time-smeared odd field and its adjoint let $v,w$ be
their full vacuum vectors. [SpatialSpectrum](XuGap/SpatialSpectrum.lean)
uses the finite joint measure $\mu_v$ and spatial translations
$U(x)$. If the spatial projection of a measurable set $S$
is in the plateau box of the kernel $g$, with half-widths
$b_0,b_1,b_2$, then
$$
 \mu_v(S)=
 \left\langle P(S)v,\int g(x)U(x)v\,d^3x\right\rangle .
$$
By [VacuumLocality](XuGap/VacuumLocality.lean), Cauchy–Schwarz
and the anticommutator estimate bound this by
$C(v,w)b_0 b_1 b_2$. Here $C(v,w)$ is the sum of squared norms
times the fixed locality-ball volume and squared kernel integral.
[VacuumOrbit](XuGap/VacuumOrbit.lean) uses cross locality between
every two rotated fields. For rotations $V$ close to the identity
the same proof on $v-Vv,w-Vw$ has constant at most any prescribed
$\varepsilon>0$ by strong continuity.

For energy $0<E\le1$, [InteriorBoost](XuGap/InteriorBoost.lean)
puts every boosted timelike momentum $p$ of the original
energy band in the window
$$
  p^0\le1,\quad |p^1|,|p^2|\le E,\quad
  0<p^0-|\mathbf p|\le p^0-p^3\le2E^2 .
$$
Its spatial distance from $p^0$ times the north pole is at most
$3E$. Below any fixed $d>0$ the box estimate costs $C(v,w)dE^2$.
For the other momenta, [CapTurn](XuGap/CapTurn.lean)
maps the pole to $(u,v',\sqrt{1-u^2-(v')^2})$ by two
reflections, with a continuous choice equal to the identity at zero.
Choose $0<\delta\le1/2$ small enough for the difference estimate
on the square $[0,\delta]^2$. [CapGrid](XuGap/CapGrid.lean)
takes both parameters in multiples of $8E/d$ strictly below
$\delta$. At each fixed $p^0\ge d$ the centers are separated
by at least $8E$. There are $\lceil\delta d/(8E)\rceil^2$
disjoint copies, all in the same rotation-invariant strip.

[CapAverage](XuGap/CapAverage.lean) and [BandSplit](XuGap/BandSplit.lean)
therefore give
$$
 \frac{\mu_v(\mathrm{thinBand}(E))}{E^2}
 \le C(v,w)d+2\varepsilon+
    \frac{128\,\mu_v(0<p^0-|\mathbf p|\le2E^2)}{(\delta d)^2}.
$$
Choose $d$ and $\varepsilon$ first. For their fixed $\delta$
the last measure tends to zero by continuity from above.
[TimelikeBand](XuGap/TimelikeBand.lean) thus proves that the
projected norm divided by $E$ tends to zero. Cone-supported
measures contribute nothing to the strip.

[InteriorFrame](XuGap/InteriorFrame.lean) removes the common time
smear with loss at most two. At boost weight $j$ the inverse
boost contributes $E^j$. [TimelikeOdd](XuGap/TimelikeOdd.lean)
obtains, for the compressed field $A$, timelike projection $P(E)$,
vacuum $\Omega$ and any scale function $\tau$ of the fixed shell test,
$$
  \lim_{E\downarrow0}
     \frac{\|P(E)A_{\tau(E)}\Omega\|}{E^{j+1}}=0 .
$$

[TimelikeKernel](XuGap/TimelikeKernel.lean) integrates the square
of the invariant mass squared against each joint vector measure
in the forward energy band. Its positivity set is exactly the
timelike part. Thus the kernel of this projection is the kernel
of the mass-squared operator after energy compression.
[InteriorCharge](XuGap/InteriorCharge.lean) uses commutation
with the four generators to preserve that kernel for both
charges. Adjointness gives commutation with $P(E)$, and the
charge bound annihilates the zero-energy vacuum.

For the even estimate [TimelikeAlgebra](XuGap/TimelikeAlgebra.lean)
uses the two inner variations of weight $j+1/2$.
Write $x$ for the projected even vacuum norm and $y,z$
for the two projected odd norms on the divided test of §2.11.
[VacuumVariation](XuGap/VacuumVariation.lean) and
[TimelikeEven](XuGap/TimelikeEven.lean) give, at fixed
$s=\tau/E>0$,
$$
    \tau x\le\sqrt E\,(y+z),\qquad
    0\le\frac{x}{E^{j+1}}
       \le\frac1s\left(\frac{y}{E^{j+3/2}}+
                        \frac{z}{E^{j+3/2}}\right)\longrightarrow0 .
$$
[TimelikeCover](XuGap/TimelikeCover.lean) sums both strict estimates
over the fixed angular subdivision and spin expansion. There is no
uniform strict rate here as $s$ tends to zero. The common realization
of the domains, joint spectral calculus and covariant field orbits
on the sector of §2.19 belongs to H1.

### 2.13. Displacement integral and endpoints

Proof **147577e08dff5f307da064a0a770777c718b4b4d**.
[Independent AI review](formal_displacement_review_dec27.md), C6.
Xu §6, lines 957–1069, with the two-site identity of §2.8.

For the cutoff $0<E\le1$, fix an upper bound on $s=\tau/E>0$.
All reads below use a fixed smooth compact transfer test supported
where the pairing of transfer with the retained direction $n$ is nonzero.
Write $P(E)$ for the timelike projection of §2.12.
[ShellEstimate](XuGap/ShellEstimate.lean) retains both inequalities
for each compressed read $A$ with exponents $a,b$,
$$
 \|A\|\le C E^a s^b,\qquad
 \lim_{E\downarrow0}\frac{\|P(E)A\Omega\|}{E^a}=0
 \quad(s\ \text{fixed}).
$$
[ShellCharges](XuGap/ShellCharges.lean) uses commutation with
$P(E)$ and annihilation of $\Omega$. The two charges of either chirality
raise $a$ by $1/2$.

For the centered field $\sigma=S-v$, use $\partial_n\sigma=q a_n$.
[ScalarBound](XuGap/ScalarBound.lean) moves the derivative to the
divided test of §2.11. At boost weight $3/2$,
$$
 \tau\|\sigma_\tau\|\le 4\sqrt E\,C E^{5/2}s^{3/2},
 \qquad \|\sigma_\tau\|\le 4 C E^2\sqrt s .
$$
A finite angular subdivision and the centered summation of §2.11
give $\|\sigma(0)\|\le C' E^2$ after compression. The shrinking
central term tends to zero.

In [PairScaling](XuGap/PairScaling.lean) multiply the individual
$\sigma,a,b$ by $r^2,r^{5/2},r^3$ in the ordered products of §2.8.
With the velocities $\pm r/2$ along $w$, and $t=\log r$,
$$
 \begin{aligned}
  \tfrac12 r^3r^2&=\tfrac12 r^{5/2}r^{5/2}=r^4\tfrac r2,\\
  r^{5/2}r^2&=r^{9/2}.
 \end{aligned}
$$
[ScaledMotion](XuGap/ScaledMotion.lean) identifies the limiting
scaled reads as $r^4(M_r)_\tau$ and $r^{9/2}(W_r)_\tau$.
For $0<t\le\log E^{-1}$ use energy $rE$ and projection
$P((rE)/r)$ on the scaled fields. [RadialPower](XuGap/RadialPower.lean)
uses weight two to obtain
$$
 \|(M_r)_\tau\|\le C r^{-4}(rE)^3\sqrt s
                = C E^3\sqrt s\,e^{-t}.
$$
For each fixed $t>0$ the timelike vacuum norm divided by $E^3$
tends to zero. After extension by zero the same quotient is bounded
by $C\sqrt s\,\|\Omega\|e^{-t}$ on the positive half-line, where
$\int_0^\infty e^{-t}\,dt=1$. [RadialIntegral](XuGap/RadialIntegral.lean)
and [RadialShell](XuGap/RadialShell.lean) pass both estimates to
the integral. In particular,
$$
 \lim_{E\downarrow0}\frac1{E^3}
 \left\|P(E)\int_1^{E^{-1}}(M_r)_\tau\Omega\,\frac{dr}{r}\right\|=0 .
$$

At the moving endpoint $R=E^{-1}$ the scaled energy is one.
[FarEndpoint](XuGap/FarEndpoint.lean) and [UnitTerms](XuGap/UnitTerms.lean)
give
$$
 \|(W_R)_\tau\|\le C E^{9/2}s^{3/2},\quad
 \|(Z_{w,n})_\tau\|\le C E^3\sqrt s,\quad
 \|(\partial_n Y_>)_\tau\|\le C E^{7/2}s^{5/2}.
$$
For $W_R$ the extra $E$ suffices after division by $E^{7/2}$.
The high derivative acts on each test before estimation.

[DisplacementKey](XuGap/DisplacementKey.lean) identifies the original
two translated reads with $L_w a_n$ on the shell.
[RootedBound](XuGap/RootedBound.lean) proves linearity of the
integrated primitive in the dotted spinor $z$. For the difference
$$
 A=\left(L_w a_n-\partial_n\left(K_w+
                \int_1^{E^{-1}}N_r\,\frac{dr}{r}\right)\right)_\tau
$$
it proves both estimates with $(a,b)=(7/2,1/2)$. A factor $i\tau$
and one further variation give $(5,3/2)$. Recovery of the curl
from the directional estimates belongs to C7.

The input [ScaledPairFrame](XuGap/ScaledPairFrame.lean) specifies
the common motions, their point limits on the rescaled products,
a uniform even boost family with fixed-separation timelike inputs,
and a uniform odd boost frame at the terminal energy. The unit
identity supplies the same primitive and the high point derivatives.
Deriving these data simultaneously for all samples and tests from
the continuum hypotheses on the sector of §2.19 belongs to H1.

### 2.14. Two real circles through both poles

Input **bf98aac1b5c48fb2550342c34fd0ada62658018c**,
proof **73218fa6f98f6e8c76782025a3400ad8f9e506af**.
[Distinct internal AI review](formal_gradient_review_dec27.md), C7.
Xu §6, lines 1044–1069 and Appendix C.3, lines 1849–1889.

For every nonzero transfer $k$, [PolePair](XuGap/PolePair.lean)
chooses an orthogonal spin frame $u,v$ with both
$k(u,\bar u)$ and $k(v,\bar v)$ nonzero. The rays of
$u,v,u\pm t v$ lie on one real circle and the rays of
$u,v,u\pm itv$ lie on another. [PolarCover](XuGap/PolarCover.lean)
chooses $t>0$ small enough that all six pairings are nonzero on
one open neighborhood of $k$. This also works when $k$ has rank
one. Normalize each real direction to time component one by
[RayScale](XuGap/RayScale.lean).

The [inverse of the two-site coefficient](XuGap/FixedInverse.lean)
is taken on physical frequencies. It agrees with the reciprocal
on the ball of radius $1/2$, containing all transfers of norm at
most $4E$ when $0<E\le1/8$. The nested Fourier integrals give
the product of the multipliers by [NestedShell](XuGap/NestedShell.lean).
By [RootRemoval](XuGap/RootRemoval.lean) this fixed inverse preserves
both the uniform shell estimate and the strict timelike vacuum limit.

Pass to the [quotient](XuGap/ShellQuotient.lean) by the families
satisfying those two estimates with powers $(7/2,1/2)$. For the
bidegree $(1,2)$ field $A$ of Appendix C.3 the equation
$A(u,z)=k(u,z)Y_w(z)$ on each circle determines both values of
the linear primitive $Y_w$ in the dotted frame from the two shared
poles. Thus the same primitive can be subtracted on both circles.
This is a statement on smooth tests. The pole divisions act on the
test before evaluation, as in [CircleGradient](XuGap/CircleGradient.lean).

In the chosen frame, after subtraction and removal of the two
pure coefficients, write the remaining polynomial as
$$
 A((x,y),(f,g))=yf^2 A_{100}+xfg(A_{001}+A_{010})
                +xg^2 A_{011}+yfg(A_{101}+A_{110}).
$$
At $(x,f)=(1,1)$ set $(y,g)=(\pm t,\pm t)$ and
$(\pm it,\mp it)$. The odd and even parts give
$$
 A_{100}\pm(A_{001}+A_{010})=0,\qquad
 A_{011}\pm(A_{101}+A_{110})=0 .
$$
[TwoCircles](XuGap/TwoCircles.lean) proves this for every complex
module. [PolarCurl](XuGap/PolarCurl.lean) cancels the common
gradient and sums a finite smooth subdivision of the test support.
No bound on the primitive and no division by $k^2$ occurs.

For fixed compact smooth transfer test away from zero, relative
transfer $0<s=\tau/E\le S$ and one fixed polarization $z$,
[CurlBound](XuGap/CurlBound.lean) gives the norm bounds
$$
 \|P_E C(z)_\tau P_E\|\le C_1 E^{9/2}s^{3/2},\qquad
 \|P_E(Q_\beta C(z))_\tau P_E\|\le C_2 E^5s^{3/2}.
$$
Here $C_1,C_2$ are independent of $E,s$. At fixed $s$, applying
the timelike projection to the image of the vacuum and dividing
by the corresponding energy power gives a limit of zero in both
cases. [CircleMotion](XuGap/CircleMotion.lean) uses one linear
primitive per circle before choosing the test. Obtaining the
simultaneous realizations and the adjoint data in a common continuum
theory is a separate obligation.

### 2.15. The real tensor and its two chiral components

Input **4ffdc6654be6dd5a322e5f9e842ac3e6d8c8425d**,
proof **ef4a25619eebb4b343223a1d2b95ae9b4dd46fe2**.
[Distinct internal AI review](formal_tensor_review_dec27.md), D1.
Xu §§6–7 and Appendix D.1, lines 1893–1919.

At dotted polarization $z$ write $j_a=J_{az}$ for the axial vector
and $p_a=-i\partial_{az}$. In physical charges the symmetric
Ferrara–Zumino input has real stress coefficient $\kappa\ne0$.
The product of the two descent phases is $i$.
[HookFrame](XuGap/HookFrame.lean) uses the adjoint anomaly and
$\bar Q_z^2=0$ to recover the skew part. [HookVariation](XuGap/HookVariation.lean)
then gives
$$
\begin{aligned}
 Q_b\bar Q_z j_a
 &=\kappa T_{az,bz}+\tfrac32p_bj_a-\tfrac12 p_aj_b,\\
 Q_b(p^a\bar Q_z j_a)
 &=-i\kappa\partial_z^a T_{az,bz}
     -\tfrac32\partial_{bz}\partial_z^a j_a.
\end{aligned}
$$

Let $\Pi$ remove the symmetric first pair, the three-form and the
metric trace, as in [HookProjection](XuGap/HookProjection.lean).
For lower spacetime components $\mu,\nu,\rho=0,1,2,3$ put
$$
 D_{\mu\nu\rho}
 =\Pi\big(\partial_\mu T_{\nu\rho}
          + c\,\partial_\rho(*dJ)_{\mu\nu}\big).
$$
[HookMetric](XuGap/HookMetric.lean) checks the Pauli conversion with
$\eta=\operatorname{diag}(1,-1,-1,-1)$ and $\varepsilon_{0123}=1$.
The Lorentzian star exchanges the electric and magnetic entries,
with a minus on the return. For the tested eigenvalue
$\lambda_*=\pm i$, the alternating contraction $\mathcal R_z$ of
the first two slots satisfies
$$
\begin{aligned}
 (\mathcal R_zD)_b
 &=-\partial_z^aT_{az,bz}-2c\lambda_*\partial_{bz}\partial_z^a j_a,\\
 2i\kappa c\lambda_*&=\tfrac32,\qquad
 c=\frac{3}{4i\kappa\lambda_*}\in\mathbb R .
\end{aligned}
$$
The conjugate identity follows from [HookStress](XuGap/HookStress.lean).
Both $i\kappa$ and $\lambda_*$ reverse sign. For the adjoint test
at momentum $k$ use $\overline{\chi(-k)}$. Pauli transposition
separately reflects the second spatial coordinate.

[HookSplit](XuGap/HookSplit.lean) reconstructs the projected tensor
from the two polarized cubics. Thus §2.14 with the two charge
actions gives [the real component bounds](XuGap/HookShell.lean).
For $0<E\le1/8$ and $0<s=\tau/E\le S$,
$$
 \|P_E(D_I)_\tau P_E\|\le C E^5s^{3/2},
 \qquad
 \lim_{E\downarrow0}E^{-5}\|P(E)(D_I)_{sE}\Omega\|=0
 \quad\text{for fixed }s.
$$
Here $I$ ranges over all 64 Cartesian entries and $P(E)$ is the
timelike projection. This uses the same compression and translations
for both chiralities, including the two families of circle inputs.
The null part of the vacuum vector requires a separate argument.

### 2.16. The null cone and the innermost transfer

Input **8050f2740bc2237c508c00f275188c3d2c42de19**,
proof **ec101b730e82ddf05a762b4f4280586d24b979c0**.
[Distinct internal AI review](formal_cone_review_dec27.md), D2.
Xu Appendix D.1, lines 1920–1942.

Let $s(k,v)$ be the squared axial spectral amplitude at momentum $k$
on a pair $v$ of Weyl test spinors. With a common sigma-finite
control measure $\mu$, covariance gives
$$
 s(k,v)\,d\mu(k)=s(gk,gv)\,d((g^{-1})_*\mu)(k).
$$
[Cross multiplication](XuGap/ConeDensity.lean) for tests $v,w$,
[Fubini](XuGap/ConeOrbit.lean) and a countable dense family give,
for almost every $k$ with nonzero form and almost every $g$,
$s(gk,gv)=c_gs(k,v)$ for all $v$, with $c_g>0$.
At such a $k$, take any $h$ fixing $k$. Right translation preserves
Haar null sets. Choose $g$ for which both $g$ and $gh$ work. Then
[for every stabilizer element](XuGap/ConeStabilizer.lean)
$$
 c_gs(k,hv)=s(gk,g(hv))=c_{gh}s(k,v).
$$

For the Pauli matrix $K$ of $k$ and dotted spinor $w$, put
$n=(-(Kw)_1,(Kw)_0)^t$ and $Au=(u^tKw)n$.
[At $\det K=0$](XuGap/ConeSymbol.lean),
$A^2=A^tK=K\bar A=0$. Hence $1+tA$ stabilizes $k$.
For the bilinear axial amplitude $J$, a nonunit factor forces $J=0$
by applying the identity first to $(Au,\bar A z)$, then to
$(Au,z),(u,\bar A z),(u,z)$. At unit factor, use
$\|x+y\|^2+\|x-y\|^2=2\|x\|^2+2\|y\|^2$ with the two signs of each
shear. [The two parameters](XuGap/ConeShear.lean) $t=1,i$ give
$$
 J(Au,z)+J(u,\bar A z)=0,\qquad
 iJ(Au,z)-iJ(u,\bar A z)=0.
$$
[Both axial curls vanish](XuGap/ConeDerivative.lean), including
at $k=0$ by the derivative symbol. The two graded variations commute
with the timelike projection on vacuum vectors by
[ConeCharges](XuGap/ConeCharges.lean). The two cubics of §2.15
therefore [remove the null contribution](XuGap/ConeTensor.lean)
of every Cartesian component.

For each fixed $0<E\le1/8$ let $U_n$ be the inner cutoff at transfer
$4^{-n}E$, with $U_0=P_ED_IP_E$. Every component is a sum of
derivatives, so [the final cutoff tends to zero](XuGap/ConeLow.lean).
Thus
$$
 \|U_n-U_{n+1}\|\le CE^5\,8^{-n},\qquad
 \|U_n\|\le \tfrac87 CE^5\,8^{-n}.
$$
Apply the timelike limit to the finitely many differences up to $n$
and then send $n$ to infinity. [TensorMotion.strict_vacuum](XuGap/ConeStrict.lean)
gives
$$
 B(E)\le\tfrac87 CE^5,\qquad
 \lim_{E\downarrow0}\frac{\|P_ED_I\Omega\|}{E^5}=0 .
$$
Common spectral amplitudes, spin covariance, band actions and the
input realization of §2.15 remain necessary for composition. The
operator limit with the same denominator needs the local estimates
of D3–D6.

### 2.17. The small-region estimate

Input **0859053e07c8f1e111c2eaa049679992c654756a**,
proof **f9563938122313144a0cd47b49a599660fc49bbb**.
[Distinct internal AI review](formal_local_review_dec27.md), D3.
Xu Appendix D.2, lines 1944–2002.

At energy $E$ and radius $r$, work at radius one with $e=Er$.
Let $A$ be a time-smoothed even Hermitian contraction, $Q_0$ a
Hermitian charge and $\Gamma$ the grading. With $H$ in these units,
put $N=1+H$ and $S=i\Gamma[Q_0,A]$ on the common smooth domain.
[Time differentiation](XuGap/BallSmooth.lean) gives bounded iterated
commutators of $A$ with $N$. For every natural $m$ the charge bound gives
$\|N^mSx\|\le C_m\|N^{m+1}x\|$ and
$\|[N^m,S]x\|\le K_m\|N^mx\|$.
If $y$ is orthogonal to $N^m(t+S)\mathcal D_\infty$, skew symmetry
and $t\ge K_{m+1}+1$ give
$
 \begin{aligned}
 \|N^{m+1}x\|^2
 &\le\operatorname{Re}\langle N^m(t+S)x,N^{m+2}x-y\rangle\\
 &\le(t+C_m)\|N^{m+1}x\|\|N^{m+2}x-y\|.
 \end{aligned}
$
Take $N^{m+2}x\to y$. Then $N^{m+1}x\to0$.
Testing against the smooth domain [gives](XuGap/GraphDense.lean) $y=0$.

For a remote generating field of energy order $m$, this density lets
the inverse $R_t$ of $t+S$ preserve the closed field graph for large $t$.
For a fixed admissible $u>0$, choose $t\ge u$ separately for each field.
[Iteration](XuGap/GraphResolvent.lean) of
$
 R_u=R_t+(t-u)R_tR_u,\qquad (t-u)\|R_t\|\le1-u/t<1
$
on both graph coordinates gives a common inverse. The opposite sign
of $S$ gives its adjoint. Thus $R_u$ commutes with the remote algebra.
For a remote even smear $B$ the [two graded identities](XuGap/GraphLocality.lean)
give
$
 [[Q_0,A],B]=0,\qquad
 \{[Q_0,A],[Q_0,B]\}
 =[[Q_0^2,A],B]-\{Q_0,[[Q_0,A],B]\}=0 .
$
Only ordinary locality with the generators and their variations,
and locality of the translation derivative with $B$, enter here.

For coefficients $(1,z)$ and their conjugates on the two chiralities,
$Q_0^2$ is twice the momentum in direction
$(1+|z|^2,2\operatorname{Re}z,-2\operatorname{Im}z,1-|z|^2)$.
The choices $0,1,-1,i$ span the four directions. For $|z|\le1$,
$\|Q_0P_e\|\le8\sqrt e$. The [full first variation](XuGap/BallColumn.lean)
enters the odd box before compression. A divided test of box cost $K$
at transfer $\tau$ contributes at most
$
 \tau^{-1}16\sqrt e\,K\tau^{3/2}=16K e\sqrt{\tau/e}.
$
Write $L$ for the sum of $16K$ over the fixed patches.
[Centering](XuGap/BallCenter.lean) removes zero transfer.
At $\tau=e4^{-j}$ the series costs $2Le$. Undoing the average and
splitting an even contraction $X$ into Hermitian parts gives
[small_ball](XuGap/BallSmall.lean)
$
 \|P_E(X-\langle\Omega,X\Omega\rangle\,1)P_E\|
 \le 8L\,Er,\qquad 0<Er\le1 .
$
The separation margin and normalized bump are fixed before $X,E,r$.
The [BallObservation](XuGap/BallObservation.lean) input to EvenLocalBand
includes smooth-domain and spectral data. Sections 2.19 and 2.20 give
a direct realization of the conclusion on a single continuum sector.

### 2.18. Short time smears in the norm of the full column

[Proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/b861ff272878c7f5121363e73bce8288b78eccd2).
[D4 review](formal_lift_review_dec27.md). Xu v2 D.3, lines 2004–2069,
using the time smears of C.1, lines 1730–1740.

In each choice of units $i$, let $V_i=P_1$ and
$Y_{ij}=P_{j+1}X_iP_{j+1}$. Put energy one in the first output
piece $[0,1]$. The remaining pieces are $(j,j+1]$ for integers $j\ge1$.
The [transfer generator](XuGap/LiftSpectrum.lean) $A_j$ on each
piece differs from $\mathrm i j$ by at most one in operator norm.
For a time test $g$, let $u_j(g)$ be the output piece applied to
the entire input band, taken in the supremum norm over $i$.
The bound $\|Y_{ij}\|\le C(1+j)^m$ and $m+3$ integrations by parts
give, with $L(g)$ the test cost in [LiftBand](XuGap/LiftBand.lean),
$
 (1+j)\|u_j(g)\|\le L(g)(1+j)^{-2},\qquad
 \|\exp(zA_j)\|\le \exp(|z|-j\operatorname{Im}z)
 \quad(\operatorname{Im}z\ge0).
$
Thus the series and its first derivative converge locally uniformly
up to the real axis. In the quotient by the closed span of columns
supported in $[-r,r]$, the translates of a smooth bump of radius
$\rho<r$ vanish on $|t|<r-\rho$. Their boundary derivative vanishes
there. [Extension by zero](XuGap/LiftEdge.lean) and uniqueness give
zero on every real translate. Integrate these translates against
$g$, interchange the tests and send $\rho$ to zero.
This [density argument](XuGap/LiftDensity.lean) takes place in the
required column norm. It bypasses the auxiliary four-dimensional
Schwartz density assertion.

Fix $g$ of integral one, nonnegative and supported in $[-1/4,1/4]$.
On the first piece the conjugation error is at most
$2|t|\|Y_{i0}\|$. For any $r,\epsilon>0$,
[short_compression](XuGap/LiftShort.lean) gives one smooth $f$
supported in $[-r,r]$ such that for every $i$,
$
 \|X_i(f)V_i\|\le 2L(g)+\epsilon,\qquad
 \|Y_{i0}\|\le2\big(\epsilon+\|V_i X_i(f)V_i\|\big).
$
If $\|Y_{ij}^\dagger\Omega\|\to0$ at each fixed $j$, then
$\|X_i^\dagger(\bar f)\Omega\|\to0$ by the summable bound for
this fixed test. The [adjoint](XuGap/LiftVacuum.lean) acts before
output restriction. Its vacuum column includes arbitrarily high energies.

### 2.19. Common domain and translation spectrum

The [integration review](formal_compatibility_review_dec27.md) records
the names in **43474e2480fed024146477c89542c34dccb5f339**.
The D5 graph scale proof now lives in
[AffiliatedScale](XuGap/AffiliatedScale.lean). The original module name
belongs to the D3 proof in §2.17.

Proof **7c5c309c8330a523a8d706a79c22038df7f11f14**.
[Independent internal AI review of A1 and A2](formal_sector_review_dec27.md).

[ContinuumSector](XuGap/ContinuumSector.lean) puts the fields, charges,
vacuum and joint spectral data on one complex Hilbert space. The
spectral theorem supplies a bounded Borel calculus and finite vector
measures. Use the first energy interval through 1, followed by
$(j,j+1]$ for $j\ge1$. [SmoothDomain](XuGap/SmoothDomain.lean)
identifies rapid decrease of the norms of the interval components
with finiteness of every polynomial energy moment. The projections
exhaust the Hilbert space, and their finite sums take all vectors
into the same dense domain. In particular an atom on an interval
boundary occurs exactly once.

[ContinuumDomain](XuGap/ContinuumDomain.lean) uses sesquilinear point
forms and operators smeared with compact spacetime tests. The core
adjoint supplies the domain for the adjoint of the closure. Cyclicity
is required for the span of words of these smears on the vacuum,
including the empty word. Graded local observations are defined
using the closed graphs. [OperatorLocality](XuGap/OperatorLocality.lean)
states which graph commutations and local charge variations enter D.2.

[JointSpectrum](XuGap/JointSpectrum.lean) and
[TranslationWaves](XuGap/TranslationWaves.lean) realize the translations
by multiplication by a phase. The future cone gives an operator
bound on each component of momentum on $P_E$. Differentiating the
phase on the common domain identifies the [four generators](XuGap/FourGenerators.lean).
The [Lorentz action](XuGap/LorentzDomain.lean) and covariance are
continuum inputs. [LorentzSupport](XuGap/LorentzSupport.lean) passes
covariance to the support of the joint spectrum, including longitudinal
boosts in each spatial direction.

### 2.20. Uniform measurements in a small cone

Proof **3e2786751009bf13db031b11244bafebdc71ca85**.
[Independent internal AI review of D3](formal_measurement_review_dec27.md).
[Integration addendum](formal_measurement_merge_review_dec27.md) for
**70e21aec239e69bedf9c85c36576069634ecd7a3**. This second proof of
Xu Appendix D.2 gives the sector interface for the strict lift. The
rubric keeps the single existing D3 decision of §2.17.

Let $A$ be any even local contraction in the region $|t|+|\mathbf x|\le r$.
For $E,r>0$ and $rE\le1$, [small_measurement](XuGap/SmallMeasurement.lean)
gives one $C$ independent of $A,E,r$ such that

$$
 \|P_E A P_E - \langle\Omega,A\Omega\rangle P_E\|\le C r E .
$$

The proof first takes $A$ self-adjoint and averages it in time on
a scale $r/16$. [WeakTower](XuGap/WeakTower.lean) controls successive
time derivatives on the domain, and [AverageLocal](XuGap/AverageLocal.lean)
controls the support. The graph calculation through
[RemoteDerivative](XuGap/RemoteDerivative.lean) and
[LocalPair](XuGap/LocalPair.lean) justifies odd anticommutation
away from the enlarged region. The hypotheses here include
OperatorLocality and WardLocality at the generating fields.

An explicit finite approximation to the translation spectrum gives
[the transfer bound](XuGap/PhysicalBand.lean) after scaling the
coordinates by $r$. The [compressed null derivative](XuGap/MovingDerivative.lean)
is computed in operator norm. For the centered measurement,
[MeasureSum](XuGap/MeasureSum.lean) bounds the contribution on a
transfer annulus of scale $\tau$ by $C rE\sqrt{\tau/(rE)}$.
The annuli form a convergent geometric sum. The centered zero-transfer
term is removed before the estimate is taken back to $A$.
[UndoAverage](XuGap/UndoAverage.lean) costs at most $rE$ in the
compressed norm. Real and imaginary parts give the assertion for
all even contractions. At $r=\eta/E$ this gives the uniform bound
$C\eta$ used in separation.

### 2.21. Short time supports and local columns

Proof **efa1d469ebb69fd4d4ea313bcf502d9f72848c79**.
[Independent internal AI review of D4](formal_short_review_dec27.md).
Xu Appendix D.3. The proof in §2.18 and its evidence remain the basis
for the D4 score. This version supplies the time averages on the same
smooth sector as the local observations in §§2.19–2.20.

The source of uniformity in [ShortSpan](XuGap/ShortSpan.lean) is
the choice of a single normed space for the family of scales.
The one-sided spectral condition gives continuation into the upper
half-plane. A continuous linear functional annihilating the orbit
on a real interval vanishes on the full orbit by boundary
continuation and uniqueness. Hahn–Banach then gives density in the
closed span. In [UniformOrbit](XuGap/UniformOrbit.lean) one finite
linear combination of shifts from the prescribed short interval
approximates the required integral simultaneously at all scales.

[SmoothedColumn](XuGap/SmoothedColumn.lean) supplies summable
bounds after preliminary smoothing. The fixed transfer window
in [ColumnWindow](XuGap/ColumnWindow.lean) keeps the entire first block
and kills the blocks with output index at least three. The norm
bound for this window is chosen before the requested accuracy and
support radius. [ColumnVacuum](XuGap/ColumnVacuum.lean) uses fixed-block
vacuum convergence and a summable bound for the high tail.
[ShortLift](XuGap/ShortLift.lean) retains the conjugate coefficients
in the adjoint vacuum vector.

### 2.22. Bounded local approximation and separation

Proof **e5fc3d90e6f95f2fbc65f64f129e8c3c4237de13**.
[Independent internal AI review of D5](formal_graph_review_dec27.md).
Xu Appendix D.3.

The projection onto the graph of the rescaled closed smear supplies
the bounded approximants in [AffiliatedScale](XuGap/AffiliatedScale.lean)
and [GraphApprox](XuGap/GraphApprox.lean). The construction preserves
locality and parity. For a short sum [GraphSum](XuGap/GraphSum.lean)
uses the common adjoint domain to obtain a single-valued closure.

For a closed smear $S$, let $Bv=S(Pv)$ on the input band $P$
and $z=S^*\Omega$. At the small parameter $t>0$ the even local
effect $L_t$ is a positive contraction satisfying

$$
 \|L_t v\|^2\le\operatorname{Re}\langle v,L_t v\rangle,\qquad
 \langle\Omega,L_t\Omega\rangle\le\|z\|^2/t^2,\qquad
 \|(1-L_t)Sx\|\le t\|x\|.
$$

A centered measurement error $\rho$ with
$\rho+(\|z\|/t)^2\le q^2$ gives $\|PB\|\le t+q\|B\|$.
[UniformSeparation](XuGap/UniformSeparation.lean) chooses the
tolerances using a fixed upper bound for $\|B\|$. Only after this
choice is the threshold on the adjoint vacuum vector used. This
order gives a norm estimate on the whole band.

### 2.23. Strict smallness on the physical band

Proof **e433e8af8b890734f8ac935676243e96e567a898**.
[Independent internal AI review of D6](formal_sector_lift_review_dec27.md).
Xu Appendix D.3.

[PointOperators](XuGap/PointOperators.lean) and
[RealCutoff](XuGap/RealCutoff.lean) construct the bounded operator
$D_I(E)$ of a component at the origin between two projections $P_E$.
The small-energy input is $\|D_I(E)\|\le C E^5$ below a positive
endpoint. The point form gives a polynomial bound at all other
energies. In the rescaled variables the operator is
$E^{-5}D_I(KE)$ at cutoff $K$. [SpatialError](XuGap/SpatialError.lean)
controls the first-band error of a spatial average by the support
radius, using the spectrum condition. The temporal error is
controlled by the first moment of the time test.

[PhysicalLift](XuGap/PhysicalLift.lean) proves for a finite nonempty
family of real components that

$$
 \forall\delta>0,\qquad
 \max_I\|D_I(E)\|\le\delta E^5
 \quad\text{for all sufficiently small } E>0 .
$$

It uses strict vacuum smallness of the same components, the
uniform local measurement estimate, and [the block identities of
the rescaled smears](XuGap/BandSmearing.lean). These identities
specify the spectrum and output components of each smear at each
scale. Common bounds on those columns are proved in the lift.
The reviewed D6 implication leaves the realization of these
identities on the sector to the composition step.

### 2.24. A fixed profile for the translation charge

Proof **95ced22d810684b69e3d963e4dc45e0f7cf09779**.
[Independent internal AI review of E1](formal_hook_review_dec27.md).
Xu Appendix E.1, lines 2133–2178.

Use signature $+---$ and take
$V_\mu=x^2a_\mu\theta(t/R)/6$.
[HookTrace](XuGap/HookTrace.lean) constructs $B=dV$,
$w_\beta=\partial^\alpha B_{\alpha\beta}$ and

$$
 C_{\alpha\beta\gamma}=\tfrac12
 (3\partial_\gamma B_{\alpha\beta}
 -g_{\alpha\gamma}w_\beta+g_{\beta\gamma}w_\alpha).
$$

The tensor is skew in its first two indices with vanishing cyclic
sum and trace. [HookDivergence](XuGap/HookDivergence.lean) gives
$\partial^\alpha C_{\alpha\beta\gamma}=\partial_\gamma w_\beta$
and $\partial^\gamma C_{\alpha\beta\gamma}=(dw)_{\alpha\beta}$.
On the future plateau [HookQuadratic](XuGap/HookQuadratic.lean)
gives $w=a$ and $C=0$. On the past plateau all terms vanish.
The residual $w-a\theta$ and $dw$ have compact time support.
The spatial cutoff is one through radius $2R$ and zero from $3R$.
[HookObservable](XuGap/HookObservable.lean) supplies all 64 real
Schwartz profiles at $x/R$ with the metric factors and the sign
of the charge. No further power of $R$ occurs.

[HookCharge](XuGap/HookCharge.lean) uses the weak projected field
equation for every compact hook test. Each derivative of the spatial
cutoff paired with the strip-supported tests is spacelike to a
fixed compact region for large $R$. [HookAxial](XuGap/HookAxial.lean)
uses both transpositions of the dual current and commutation of
mixed derivatives to cancel the two bulk terms. The boundary term
vanishes by locality for any relative coefficient. Conservation in
[WallStress](XuGap/WallStress.lean) removes the residual vector.
The [remaining time profile](XuGap/HookStep.lean) integrates to one.
The ordinary stress charge thus gives
$i[L_R^{(\mu)},A]=i[P^\mu,A]$ with a raised translation index.
[HookWord](XuGap/HookWord.lean) passes the identity to each finite
product using a common sufficiently large radius. Matching the weak
field equation, the D.1 components and the ordinary stress charge in
one theory is part of H1.

### 2.25. The graph projection and the two cutoffs

Proof **fcbe8ae00506a79943780c4daf6172fdc0ca9863**.
[Independent review and correction](formal_strict_review_dec27.md).
[Joint replay and attribution](formal_strict_merge_review_dec27.md).

In [SmallCutoffs](XuGap/SmallCutoffs.lean), $B(E)$ denotes the full
energy projection and $P(E)$ its strictly timelike part. For $E>0$,

$$
 B(E)\Omega=\Omega,\qquad P(E)\Omega=0.
$$

Consequently the full adjoint vacuum column in
[EffectSeparation](XuGap/EffectSeparation.lean) uses $B(E)$.
The physical time test for the rescaled column is $E^{-4}f(Et)$.
For $f$ supported in $[-r,r]$ and spatial support of radius less
than $r/E$, the double cone has scaled radius $2r$.
The graph projection proof of **uniform_graph_separation** and
[LocalPoint.strict](XuGap/SmallField.lean) give
[TensorMotion.strict and TensorMotion.start](XuGap/SmallTensor.lean)
under the stated motion, locality and smearing hypotheses. For each
$e_0>0$ and $\delta>0$, there is $0<e\le e_0$ with

$$
 \max_{I\in\{0,1,2,3\}^{3}}\|D_I(e)\|\le\delta e^5 .
$$

The sector proof in §§2.22–2.23 and this application share one
D5 decision and one D6 decision.

## 3. Dense cyclic family and spectrum

For the cutoff $d=e/4$ the data of **WardBand** give the matrix
elements of the low part of $L_R P_d$ and $L_R^\dagger P_d$
as weak smearing integrals of $D_I(e/2)$ with translated test
vectors. Both low parts are zero. With their two assumed
high-transfer limits, **recover_charge** gives strong convergence
to zero. The smear parameter can run through a sequence of radii.
Use $u_i=A_i\Omega$ for any generating family of compact local words
whose linear span is dense. The Ward identity in the input reads,
for each $i,v$ eventually,
$$
 \langle v,HP_d u_i\rangle
  =\langle L_R^\dagger P_d v,u_i\rangle
   -\langle A_i^\dagger P_d v,L_R P_d\Omega\rangle .
$$
The inner product is linear in the second argument. Thus both terms
vanish in the limit. Boundedness and density give $HP_d=0$.
Use $P_d\Omega=\Omega$ and uniqueness on the kernel for the range.

[Spectrum](XuGap/Spectrum.lean) uses the vector measures $\mu_v$.
The integral of the nonnegative part of $p^0$ over $p^0\le d$ is
zero, so $\mu_v(0<p^0\le d)=0$ for every $v$. A support point
with $p^0>0$ therefore has $p^0\ge d$. For a nonzero point put
$E=p^0$ and $r=|\mathbf p|$. The forward cone gives $E>0$.
With exponential of the longitudinal rapidity $u=(E+r)/d$,
$$
       d\le\frac{u(E-r)+(E+r)/u}{2}
         =\frac{(E^2-r^2)/d+d}{2}
       \quad\Longrightarrow\quad E^2-r^2\ge d^2 .
$$
This also excludes a nonzero null momentum without a limit in rapidity.

### 3.1. One threshold in a direct integral

A positive threshold in almost every factor can have essential
infimum zero. In [Common cutoffs](../mass_gap_20261227/gap_common_cutoffs_dec27.md)
the sector may change between blocks of trial energies. Inside
each block it stays fixed. Disjoint mass windows then give a
bound on the block mean that is uniform over the sectors.
One diagonal choice makes all the fixed-band tests small.
The written argument uses increasing bounded energy cutoffs
in the original Hilbert spaces to lift this smallness. It
takes the limit at fixed transfer range before discarding
the very low transfers.

* [SpinCube](XuGap/SpinCube.lean) bounds the entries of the
  cubic spin action. [LevelScale](XuGap/LevelScale.lean)
  separates factorial scales. [LevelMean](XuGap/LevelMean.lean)
  and [LevelIntegral](XuGap/LevelIntegral.lean) handle the means,
  integration and countable sums. [LevelSelection](XuGap/LevelSelection.lean)
  chooses one level for a growing finite set of tests.
* [TrialEstimates](XuGap/TrialEstimates.lean) normalizes the
  physical estimates. [UniformShrinking](XuGap/UniformShrinking.lean)
  uses a common tolerance to exclude an adversarial sequence
  of sectors. [CommonWard](XuGap/CommonWard.lean) passes from
  common vanishing to the spectral result with separate charge
  limits in each sector. [IntegratedSupport](XuGap/IntegratedSupport.lean)
  passes a common mass bound to the disintegrated vector measures.
* The sequential lift, field estimates, Ward data and
  disintegration remain inputs to these formal results.
  The [finite checks](../mass_gap_20261227/check_gap_common_cutoffs_dec27.mjs)
  cover the exponents, boosts and operator signs. The analytic
  estimates require the written proofs and their hypotheses.

### 3.2. Boosted columns in invariant mass windows

The fifteen additional modules at
[`c147ed78`](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/c147ed782bc4e8935695d214941e7ca36f5e4168)
expand the spectral estimates in §§1–3 of Common cutoffs.
The [scope review](formal_common_windows_review_dec27.md)
records the hypotheses still needed.

* [NullMesh](XuGap/NullMesh.lean), [MassRim](XuGap/MassRim.lean)
  and [RimPower](XuGap/RimPower.lean) cover the region
  $p^0\le b$, $0\le p^2\le (b/n^2)^2$, including the vertex.
  The squared norm divided by $b^p$ costs $O(n^{3+q-p})$.
  Here $q$ controls the squared boost entries.
  [CovariantRows](XuGap/CovariantRows.lean),
  [TensorBoost](XuGap/TensorBoost.lean),
  [NullMass](XuGap/NullMass.lean) and [SpinGrowth](XuGap/SpinGrowth.lean)
  apply this to the rank-three real tensor and cubic spinor.
  The exponents are $-1$ and $-3$. The input measures can
  have infinite total mass.
* [MassWindows](XuGap/MassWindows.lean),
  [InteriorAverage](XuGap/InteriorAverage.lean) and
  [SectorOrbits](XuGap/SectorOrbits.lean) use a single finite
  measure for the local smeared vector in each sector of a block.
  The rotation argument retains a common modulus for the
  difference vectors as an assumption. [WindowFrame](XuGap/WindowFrame.lean)
  tracks invariant mass under the boost.
  [WindowOdd](XuGap/WindowOdd.lean) and
  [WindowEven](XuGap/WindowEven.lean) bound the restricted
  columns given the spectral, translation and charge identities.
  In the even estimate the inverse derivative is used on a
  patch where it is bounded in the divided variables.
* [WindowSum](XuGap/WindowSum.lean) controls a telescope of
  differences with a uniformly small tail.
  [FullVacuumMean](XuGap/FullVacuumMean.lean) recovers the
  full mean by fixing the relative width first. At this pin
  the restricted curl estimate remains an input to
  `SpinVacuum.mean_of_window`. Neither the continuum
  realization of that input nor the operator lift is part
  of those fifteen modules.

The 56 public declaration reports of these additional modules
were checked individually at trust zero. This supplementary
work gives no additional D2 or H1 credit. For the stronger
estimate on ordinary dyadic intervals see
[Inverse moments](../mass_gap_20261227/gap_dyadic_moment_dec27.md)
and its [separate written review](../mass_gap_20261227/gap_dyadic_moment_review_dec27.md).

### 3.3. From mass intervals to a finite set of starting scales

The [thirteen modules at b6f9f854](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/b6f9f854f5732b9b2b7c8f0cf6683cf8456abd15)
supply two conclusions under separate sets of assumptions.
See the [scope review](formal_moment_scope_review_dec27.md).

First, [WindowColumns](XuGap/WindowColumns.lean) and
[WindowGap](XuGap/WindowGap.lean) join the estimates of §3.2 to
the uniform compression and Ward theorems. The input includes the
means for the fixed shell differences, the uniform tail, the operator
lift, the compression estimates and the Ward and spectrum data.
A single positive $d$ works for every sector in the given family.
For vector measures with the stated disintegration on open sets,
[VacuumAtom](XuGap/VacuumAtom.lean) identifies the full energy
projection at every $0\le b<d$ with the projection at momentum zero.
The latter can have rank greater than one.

Second, the proof of [Inverse moments](../mass_gap_20261227/gap_dyadic_moment_dec27.md)
allows a finite bound on how many consecutive tests can fail.
[FaceAxis](XuGap/FaceAxis.lean) and [FaceMesh](XuGap/FaceMesh.lean)
choose a large coordinate and its sign, then use just the other
two coordinates to cover the sphere. At boost $n\ge1$ this costs
at most $726 n^2$ cells. [FaceEnergy](XuGap/FaceEnergy.lean)
maps the outer energy shell at invariant mass at most $s$ into
energy at most $3s$. [MassTransport](XuGap/MassTransport.lean)
uses a row inequality on each *unchanged* mass interval. Its
iteration from scale $s$ to $2^ks$ costs at most
$1452 A (2^k)^{q+2}$ for squared matrix growth $A n^q$.

[MomentScale](XuGap/MomentScale.lean), [MomentSplit](XuGap/MomentSplit.lean)
and [MomentBudget](XuGap/MomentBudget.lean) normalize by energy
to power $p=q+2+d$. Here $d>0$ denotes an integer exponent.
The row inequality, the coarse spectral bound and an upper bound $U$
on the timelike rest series enter explicitly. With these inputs,
the weighted difference sum for any two finite ranges and
$1\le w<2^d$ is at most
$$
                  \frac{1452 A U}{1-w2^{-d}}.
$$
The low-mass remainder tends to zero by the coarse bound.
This includes the null contribution. The [series argument](XuGap/SeriesBudget.lean)
and [finite selection](XuGap/FiniteStart.lean) feed
[MomentStart](XuGap/MomentStart.lean). Given also the sequential
operator lift and trial inequalities, it supplies a bandwidth $K$,
a first level $J$ and an explicit final level $J+$`startCount`.
The same final level works even if different sectors have different
good tests in the interval. Neither the lift nor a numerical value
of $K$ follows from the series inequality. No additional formal
rubric row is claimed for either result.

### 3.4. Unit spinors and the spatial transfer estimate

These lemmas address the compatibility of the physical charges,
dilation and dual boost in Xu §6 and C.2. See the
[scope review](formal_spinor_cost_review_dec27.md) of the six modules
at `aac42a81341cd4e3fb2539e586badc181f7a7b38` in [#1093](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1093).

For $\|u_0\|^2+\|u_1\|^2=1$, contract the two components on **one**
vector before taking a supremum. The identity
$$
  (\alpha a+\beta b)^2+(\alpha b-\beta a)^2
   =(\alpha^2+\beta^2)(a^2+b^2)
$$
with nonnegative norms reduces the estimate to the trace of the
supersymmetry algebra. [SpinorCost](XuGap/SpinorCost.lean) gets
$2\sqrt E$ uniformly for each chiral combination.
[SpinorBand](XuGap/SpinorBand.lean) proves that the complementary
spinor $(-u_1,u_0)$ gives determinant one with $\bar u$. It also
proves annihilation of the vacuum and preservation of the interior
projection. [SpinorMixed](XuGap/SpinorMixed.lean) contracts the mixed
bracket in both slots. With lengths measured in units of $r>0$ the
cut is $e/r$, the charges acquire $\sqrt r$ and the generator $r$.
[SpinorScale](XuGap/SpinorScale.lean) checks both the cost and the
derivative on the rescaled orbit.

[EvenSpinor](XuGap/EvenSpinor.lean) applies the two odd estimates
at weight $j+1/2$ to a regular even orbit with this derivative.
The even result has order $E^{j+1}\sqrt{s}$ and its strict timelike
vacuum limit is for each fixed admissible $s$. An odd estimate at one
separation alone would not give the required uniform radial bound.

[BoostInsert](XuGap/BoostInsert.lean) derives the second translation
in a boosted spatial box directly from a TransferBand. If $R$ fixes
time, its dual displacement is
$$
 R^{-1}\big(y_3(e^{-1}-e)/2,\ y_1,\ y_2,\ y_3(e^{-1}+e)/2\big).
$$
After adding this displacement to the first argument, the phase
factors into the original phase and the spatial phase at the boosted
momentum. In particular there is a common plane wave expansion, with
the original uniform bound. This identity does not assume a density
of the transfer measure. The physical odd estimates and construction
of the separated-field and collision inputs are outside this result.
No additional rubric credit is claimed.

### 3.5. Descent in an arbitrary spin frame

[Proof commit](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/b9d1a97a0c66608bcf669e386def3108b6b90727)
and [scope review](formal_frame_curl_review_dec28.md).
This is a point-field calculation for both chiralities. It uses the
conventions of Xu v2, §4 and Appendix A, source
lines 804–831 and 1422–1443. The indices in Lean start at zero.

Write $c=c_X\ne0$, $S=c^{-1}X$ and $c_1=-1/(2c)$. For an ordered
pair of dotted spinors $z,t$ put $[z,t]=z_0t_1-z_1t_0$ and require
$[z,t]=1$. For any dotted row $r$ let $p_i(r)=\sum_j r_j d_{ij}$,
$J_i(r)=\sum_j r_j J_{ij}$ and $q_r=\sum_j r_j\bar Q_j$.
[CurrentScalar](XuGap/CurrentScalar.lean) and
[SpinBasis](XuGap/SpinBasis.lean) give
$$
 q_t S=0,\qquad q_tq_z J_{ij}=-2c\,d_{ij}S,\qquad
 a_i(r)=c_1 q_z J_i(r),\qquad q_t a_i(r)=p_i(r) S.
$$
The divergence equation and the mixed bracket give the double
variation. The order of the determinant matters. It fixes the sign
of the antisymmetric product of the two dotted charges.

Suppose $p_1(z)a_0(z)-p_0(z)a_1(z)=q_t B$. Let
$B_{10}=B$, $B_{01}=-B$ and $B_{00}=B_{11}=0$.
[RowCurl](XuGap/RowCurl.lean) and
[RowExpansion](XuGap/RowExpansion.lean) then prove
$$
 p_i(r)a_k(z)-p_k(z)a_i(r)=
 q_t\left([r,t] B_{ik}+[z,r]\left(\tfrac12 Q_i a_k(z)-c_1 p_k(z)J_i(z)\right)\right).
$$
The two coefficients come from $r=[r,t]z+[z,r]t$. This formula
includes the cases $r=z$ and $r=t$. It requires no division by
an individual spinor component.

[ReferenceCurl](XuGap/ReferenceCurl.lean) uses the supplied reference
identity in the point multiplet at $z=(1,0)$ and $t=(0,1)$.
[DaggerScalar](XuGap/DaggerScalar.lean) supplies the conjugate equation.
Transposing the current and derivative indices produces the opposite
orientation. The same nonzero adjoint phase occurs on both sides.
[SpinPush](XuGap/SpinPush.lean) derives the transformation of the
derivatives from that of the two charges. [SpinCurl](XuGap/SpinCurl.lean)
then transports the reference equation to the chosen frame.

The result requires the multiplet equations, a realization of the
charge and current transformations, and the specified adjoint for
the second orientation. It leaves the physical origin of the
reference curl, the condensate and the estimates on products at
distinct points open. The eight modules add 38 audited results and
claim no new rubric credit.

### 3.6. Nonvanishing with a common bound in physical sectors

[Finite magnetic profiles](../mass_gap_20261227/gap_finite_magnetic_dec28.md)
and [review](../mass_gap_20261227/gap_finite_magnetic_review_dec28.md)
describe the hypotheses and the 41 statements at the
[proof pin](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/65ee1d44f011863864c9d9ca2ba37bb7c4a86e5b).

For a contraction on four columns of norms at least $15/16$, let
$t_i$ be half the trace of the positive matrix $H_i$ associated
with profile $i$ of a partition of unity. If the total $t_j$ in
each discarded neighborhood is at most $1/4$, the retained sum of
$t_i t_j-\operatorname{Tr}(H_iH_j)/2$ is at least $7/8$.
[MagneticFrame](XuGap/MagneticFrame.lean) proves the frame estimate.
[MagneticMargins](XuGap/MagneticMargins.lean) uses a total error
budget of $1/8$, a positive common factor on a patch, a
nonnegative marginal and an upper bound on the denominator.

[WardTransfer](XuGap/WardTransfer.lean) allows the primitive to grow
at short distances. It uses the Ward limit only after fixing a
collision scale. [CommonChiral](XuGap/CommonChiral.lean) concludes
that the limiting coefficient $\xi$ is real and at least
$\gamma=\mu(A)c/Z>0$. Here $A$ denotes the patch in Lean, $c$ the
floor on it and $Z$ the cap on the full denominator. With its
own sector comparison, $v^2=\xi$ and for $|t|\le1$,
$$
  \left\|(2v\cos(t/2))^{-1}\right\|\le (7\sqrt\gamma/4)^{-1}.
$$
The physical inputs include the estimates on the auxiliary patch,
the common local expansion, Ward comparisons, the chiral relation
and the passage to sectors. The result controls only this inverse
factor in the mass-gap argument.

## 4. Mass gap completion standard

**100 points require an unconditional proof of the mass gap for the constructed theory.**
The [version 2.0 standard](COMPLETION.md) specifies the physical theorem,
the nine parts of its proof and the review procedure. [SCORE.md](SCORE.md)
is generated by [verify.py](verify.py) from the [rubric](rubric.tsv) and
[pinned evidence](evidence.json).

A1–G6 measure conditional deductions, with a ceiling of 92. H1 requires
one composed Lean theorem from the stated continuum hypotheses for
the entire physical vacuum sector. It is compulsory and carries zero
points. U1 carries the last eight points as a single award. It requires
a separate trust-zero checked unconditional Lean theorem of the pinned
actual lattice-to-gap statement, and an independently reviewed proof of the construction and every
assumption in the application of H1, with its elaborated signature and
recursive premise inventory and checked theorem suppliers pinned.
A Markdown-only dossier cannot earn U1. The
construction has its own [ledger](../../milestones/README.md).

The weights record proof obligations. They give no estimate of
research time or likelihood of success. For example, G1 assumes
quantitative approximation by local states. G3 derives the required
passage from the Hilbert-space Ward identity and density.

Under version 1.0 the independently reviewed contribution already
on main in [#1046](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1046)
meets B1–B3, F2–F3 and G1, worth seven points. It also contains
[ShellDescent](../../../lean/ShellDescent.lean) and
[ChiralMassPolynomial](../../../lean/ChiralMassPolynomial.lean),
which address possible derivations of physical inputs outside this
conditional implication. They are recorded separately to avoid
awarding points twice. The [version history](COMPLETION.md#version-history)
records the reassignment of the final eight points.

The [application comparison](../mass_gap_20261227/README.md) and its
[independent audit](../mass_gap_20261227/pr1046-mass-gap-comparison-independent-audit-dec27.md)
distinguish the local chiral relation from nonvanishing of its
constant.
The subsequent written argument uses [separated descent](../mass_gap_20261227/gap_separated_descent_dec27.md),
[locality of the curl](../mass_gap_20261227/gap_curl_locality_dec27.md)
and [sector reduction](../mass_gap_20261227/gap_sector_dec27.md).
[Nonvanishing](../mass_gap_20261227/gap_nonvanishing_dec27.md)
uses an auxiliary fixed magnetic period to obtain a positive chiral
moment for the selected construction under its cited November and
construction inputs. That note concludes sectorwise almost
everywhere. The common bound requires a further argument, given in
[Uniform](../overlap_adjoint_20261205/overlap_gap_ward_uniform_dec27.md),
[Application](../overlap_adjoint_20261205/overlap_gap_application_dec27.md)
and alternatively in §3.1 above. See also [Edge](../overlap_adjoint_20261205/overlap_gap_edge_dec27.md)
for the first mass.
These written implications receive no Lean credit here. The construction
has a separate ledger.

### Strict field and magnetic implications, 28 December

[SpinMultiplet.gap_of_collision_tensors](XuGap/GapFromCollisionTensors.lean)
uses a single point multiplet. Its [four low powers](XuGap/QuarticPower.lean)
are $2,5/2,5/2,3$ for the fluctuation, null current, displacement
one-form and two-form primitive. The spin-two tensor at the first
spinor is the exceptional field of the curl. The [tensor review](formal_collision_tensors_review_dec28.md)
identifies the remaining two Wilson columns, collision relations,
locality, stress, spin and nonzero vacuum inputs.

In [MagneticComparison.identify](XuGap/MagneticComparison.lean), $u$ is the
fixed magnetic reading and $\xi$ is the four-space coefficient.
The separated smear and neutral comparison give

$$
u=\xi\,S.\mathrm{profiles}(T),\qquad
\operatorname{Re}\xi\ge
\frac{S.\mathrm{numerator}(T)}{S.\mathrm{upper}\,S.\mathrm{profiles}(T)},
\qquad \operatorname{Im}\xi=0.
$$

The [magnetic review](formal_magnetic_comparison_review_dec28.md)
specifies the patch, limit, common neutral quotient, moving tests and
shell hypotheses. A proof that these data exist for the same theory and
that its scalar vacuum value has this square is still required.

The strict replay at **c64fdd67b1bfc5b361c241775dc2191dfd01babb**
checked 918 modules and 3,852 declarations. The 374 prior module pins
and all 41 scoring decisions are unchanged. The [physical field verifier](PhysicalFields/REPLAY.md)
uses its own 374-module parent at
[7b725234](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/7b72523421c6cbf519dd818ef1742df0d329fef5).
Run those instructions in a detached worktree at that commit.
[OperatorTransfer](../overlap_adjoint_20261205/OperatorTransfer/verify_transfer.py)
extracts that parent itself. Both preserve the shorter import list for
the original field modules.

## 5. Reproduction

Use Lean 4.19.0 and Mathlib commit
**c44e0c8ee63ca166450922a373c7409c5d26b00b**. In this directory run

~~~sh
lake build XuGap
python3 -I -B -W error verify.py
~~~

For a fresh dependency cache use the following before the build.
The command reads all direct Mathlib imports from the proof files.
The interpreted entry point also works where the compiled cache
executable encounters the macOS loader error for __DATA_CONST.

~~~sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get \
  $(sed -n 's/^import \(Mathlib\..*\)$/\1/p' XuGap/*.lean | LC_ALL=C sort -u)
~~~

The checker rebuilds the pinned proof files at trust level zero in a
temporary directory without the project's previous object files, checks
the public theorem audit against the Lean output and permits only the
standard propext, Classical.choice and Quot.sound axioms. Mathlib and
Lean use their normal pinned installations. Add --render to regenerate
the score page after a reviewed change. The review assesses the
meaning of the theorem statements. The checker verifies proof terms
and declared evidence.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
