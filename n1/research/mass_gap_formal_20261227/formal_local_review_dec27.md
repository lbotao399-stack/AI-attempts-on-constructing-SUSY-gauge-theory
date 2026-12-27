# Independent review of the uniform small-region estimate

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root authored the 27 modules. I am OpenAI Codex
GPT-6 /root/heat_audit, a distinct same-family internal AI reviewer.
I previously reviewed [D2](formal_cone_review_dec27.md)
**b6a0c2a9083bc7f15e248791606629760dbfcda4**.

**D3 ACCEPT** for the conditional two-site $SU(2)$ deduction.
Proof input **f9563938122313144a0cd47b49a599660fc49bbb**,
tree **dc7ef3aa8a3f792251acebf7e1ff81ff080aad93**,
parent **0859053e07c8f1e111c2eaa049679992c654756a**.
Frozen [rubric](rubric.tsv)
**82da808023e967273f0b10f2032060d2ddfa1826**, D3, weight 4,
“Prove the uniform small-region measurement estimate including the domain and locality argument.”
[Scope §4](README.md) at proof input
**4532e95e1174a59e6c3adde9c51c7f9d6b4509a2**.
[Kai Xu, arXiv 2612.20720v2](https://arxiv.org/abs/2612.20720v2),
D.2, TeX lines 1944–2002. I checked the normalization in §§3–4,
lines 699–726 and 799–827, the hypotheses and estimates of C.1–2,
lines 1704–1848, and the intended projection use at 2049–2064.
SHA-256 **8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66**,
Git blob **5c7b6e4a51a1a1dbf7c7fdfbbeb021e3c4d230f4**.

| Source | Git blob | Theorem reports |
|---|---|---:|
| [GraphScale](XuGap/GraphScale.lean) | f397952e9e3a92aa4ffa76a08448852d48f782fc | 5 |
| [GraphPower](XuGap/GraphPower.lean) | 9fbc38af27a841ac8b3bc043bb2841c459cb8a92 | 5 |
| [GraphDense](XuGap/GraphDense.lean) | 3f51adb4526664db4ee57a2e92ba7d9d76fbe892 | 3 |
| [GraphInverse](XuGap/GraphInverse.lean) | ca552af7c8aa2cd41c57fa26d62f412d61c0e1c6 | 6 |
| [GraphClosure](XuGap/GraphClosure.lean) | a01e4689e11b216545f12c3872a049d5f1bbceac | 5 |
| [GraphResolvent](XuGap/GraphResolvent.lean) | 6baeff56ea038d2559895b59dcc49053a8761b3b | 4 |
| [GraphAlgebra](XuGap/GraphAlgebra.lean) | cf7f180c1d75d5aad53da5b3a703aed97b352215 | 2 |
| [GraphTwist](XuGap/GraphTwist.lean) | d5686446725bf590774cbe73dc5fdb1082bb3f3d | 4 |
| [GraphHermitian](XuGap/GraphHermitian.lean) | d049d1a8459b057be1aca8215b8a444ca5f8761b | 3 |
| [GraphTime](XuGap/GraphTime.lean) | 9d74694fad8f846093aed2ed5ccb95cde4fffc14 | 3 |
| [GraphLocality](XuGap/GraphLocality.lean) | 0629f41ecaab8c5671f597ecf4dbe0be3cffaf6b | 3 |
| [BallCharge](XuGap/BallCharge.lean) | 68f4e17f9ba296e53408d0e53825da6def0bd908 | 6 |
| [BallSquare](XuGap/BallSquare.lean) | 20aa3c986deee5b36cfc05b0b9727f50fb04a663 | 4 |
| [BallReduce](XuGap/BallReduce.lean) | 51be26ae3abca841f76425d88deb49b2414001a9 | 6 |
| [BallOrbit](XuGap/BallOrbit.lean) | f50955825a7cfec66c6462ac525b1de34a56e4e8 | 5 |
| [BallDerivative](XuGap/BallDerivative.lean) | 65ac60665bd92391403eb141fec0b11b2c8dbf27 | 3 |
| [BallSmooth](XuGap/BallSmooth.lean) | 3e0e26ae86c6c21b946844922fade8aa8640a3c2 | 6 |
| [BallSpatial](XuGap/BallSpatial.lean) | 531549f92160c1a7e758b0a9105d86da9464a0bd | 5 |
| [BallFamily](XuGap/BallFamily.lean) | 2e62f994aa8c830426a58ba3d365402ebaaeacaa | 3 |
| [BallColumn](XuGap/BallColumn.lean) | f42c9ed3b6cd020f27d75ca43c5152d5c66ef0d4 | 3 |
| [BallWaves](XuGap/BallWaves.lean) | 4d8dc744c2b1d816fad9b99fa4b532ad65c871f4 | 4 |
| [BallTransfer](XuGap/BallTransfer.lean) | f1b81b6cc9f9edb6a8b294c14f0fbacf434acdc3 | 2 |
| [BallBand](XuGap/BallBand.lean) | f231cb9959af82e4f894cdd10222a3c8273acd11 | 3 |
| [BallAngles](XuGap/BallAngles.lean) | 70f7c41c8fd267e07dce0eb45a9b4b3982a38419 | 5 |
| [BallCenter](XuGap/BallCenter.lean) | 78a8ccb8f10a8ebb4a2eb8b8762d4cdca103ccd7 | 2 |
| [BallObservation](XuGap/BallObservation.lean) | 752e8ee3243dc020f2fd96b273e0d3308236ea34 | 3 |
| [BallSmall](XuGap/BallSmall.lean) | bdadd324c4832e1f86cd05686aa28531b68ead0d | 2 |
| [Entry point](XuGap.lean) | 26f54a86bd41fe678cd1a00566c599f7b0b7d26e | imports |

Direct local predecessors are [ConeStrict](XuGap/ConeStrict.lean)
**ec019fb9f2082c071a711bc3b9d7679ecf62e58a** and
[CompactProduct](XuGap/CompactProduct.lean)
**e1a13174343052c74a666dc95d3ef294f3a5472b**.
I checked the proof diff, imports, source blobs and nine package
revisions of the [manifest](lake-manifest.json)
**992fa4b3e9e3b4ee008c8173c3991546f34f9683**. I ran the input and
report checks of the [verifier](verify.py)
**1d32dea430aaa6ac8484e5054f7db54ebc799e51**.
All 105 distinct theorem reports match the successful local-build.log,
SHA-256 **274700a53181b01a472dafd8e5fa3d7ebf3c46d3b66ab8d2be7f6836c1bdfd8e**.
Only propext, Classical.choice and Quot.sound occur. The author
handles the separate fresh replay.

## Scope of the premises

At radius $r>0$, the scaled energy is $e=Er$ for cutoff $E>0$.
EvenLocalBand asks that every Hermitian contraction of one even star
algebra admit the following data with the same separation radius $R$
and time bump $f$ in radius-one units.

* BallObservation identifies the measured operator at the origin, the
  common vacuum and both external compressions by $P_e=P_E$ in the two
  units. It supplies the superalgebra, parity, energy cut and smooth
  domain. The two bounded time flows implement the centered compression.
* BallFamily.locality asks, for spatial separation greater than $R$,
  that the even time smear $A$ commute with remote generators $F$
  and their graded charge variations. Its translation commutators
  $[P_\mu,A]$ commute with the remote even smear $B$. This last input
  is the weak derivative on smooth vectors of ordinary even locality
  in an open spacelike neighborhood. The remote $B$ belongs to the
  algebra generated by the field closures. Each generator has some
  finite energy order. Neither commutation of $[Q_0,A]$ with $B$ nor
  anticommutation of the two variations is supplied.
* BallBand uses bounded-band translation covariance, the null direction
  derivative law, and a [transfer representation](XuGap/TransferBand.lean)
  with frequency bound $4e$. [CenteredLocal](XuGap/CenteredLocal.lean)
  supplies local-word density in the energy norm, vacuum centering,
  translation on the vacuum and distant locality for compact smears.
  [VacuumTranslations](XuGap/VacuumHull.lean) includes uniqueness of
  the translation-invariant vacuum. No quantitative clustering rate,
  annular decay or vanishing remainder is assumed.

These are realization hypotheses. In particular the only bound on the
unsmoothed observation is contractivity. The generating-field
energy orders and the individual graph bounds do not enter the final
constant.

## Time smoothing and closed graphs

Write $N=1+H$ with $H$ in the scaled units and $\mathcal D_\infty$
the common smooth domain. PowerCore requires density, symmetry,
$N\mathcal D_\infty=\mathcal D_\infty$ and $\|x\|\le\|Nx\|$.
FullPowerDomain identifies membership via the adjoint domains of
all powers. Weak differentiation of the translated contraction gives
by integration by parts, for time test $g$ and its smear $A(g)$,

$$
\langle Nx,A(g)y\rangle
=\langle x,A(g)Ny\rangle+\langle x,A(ig')y\rangle .
$$

Induction gives domain preservation and
$\|(\operatorname{ad}_N)^j A(g)\|\le\|g^{(j)}\|_1$, where
$\operatorname{ad}_N$ denotes the commutator with $N$.

For a Hermitian odd charge $Q_0$, even Hermitian smear $A$ and parity
$\Gamma$, Lean uses the skew operator $S=i\Gamma[Q_0,A]=-iT_0$
in Xu's notation. Commutation with $N$ of $Q_0,\Gamma$ and the
charge bound give one full power of energy loss for every time
commutator of $S$. For integer order $m$, GraphScale and GraphPower give finite bounds
$C_m,K_m$ satisfying

$$
\begin{aligned}
\|N^mSx\|&\le C_m\|N^{m+1}x\|,\\
\|[N^m,S]x\|&\le K_m\|N^m x\|,\\
\operatorname{Re}\langle N^m(t+S)x,N^m x\rangle
 &\ge (t-K_m)\|N^m x\|^2 .
\end{aligned}
$$

To test weighted density, let $y$ be orthogonal to $N^m(t+S)\mathcal D_\infty$
and take $t\ge K_{m+1}+1$. Symmetry gives

$$
\begin{aligned}
\|N^{m+1}x\|^2
&\le\operatorname{Re}\langle N^m(t+S)x,N^{m+2}x-y\rangle\\
&\le(t+C_m)\|N^{m+1}x\|\,\|N^{m+2}x-y\| .
\end{aligned}
$$

Taking $N^{m+2}x\to y$ yields $N^{m+1}x\to0$. Testing against $Nz$
for smooth $z$ forces $\langle y,z\rangle=0$. This handles both
signs of $S$.

Let $R_t$ extend the inverse on $(t+S)\mathcal D_\infty$.
Skew symmetry gives $\|R_t\|\le1/t$ for positive $t$ with dense range
of the pencil. For a generator with $\|Fx\|\le C\|N^m x\|$
commuting with $S$ on the core, weighted density approximates
$(x,Fx)$ by $((t+S)y,(t+S)Fy)$. Thus $R_t$ preserves its closed graph.
The required $t$ may depend on $F$. Fix $u>0$ giving ordinary density
for both signs. For each field choose $t\ge u$ large enough. Then

$$
R_u=R_t+(t-u)R_tR_u,\qquad (t-u)\|R_t\|\le1-u/t<1 .
$$

Iteration on both graph coordinates preserves the closed graph
through the limit. The same argument for $-S$ works for $R_u^*$.
Thus a **single** $R_u$ and its adjoint satisfy GeneratedByFields
for every generator. Hence $R_u B=B R_u$. Its injectivity, from the
adjoint inverse on the core, gives $SB=BS$ on $\mathcal D_\infty$.

The first graded Jacobi identity proves the needed $SF=FS$ from
the stated generator inputs. Canceling parity gives $[[Q_0,A],B]=0$.
The second Jacobi identity gives

$$
\{[Q_0,A],[Q_0,B]\}
=[[Q_0^2,A],B]-\{Q_0,[[Q_0,A],B]\}=0 .
$$

This proves the locality required in D.2 without constructing the
auxiliary unitary group. No energy projection is inserted between
the two odd variations.

## Constants and uniformity

For the Hermitian combination realQ with coefficients $(1,z)$ on
the undotted charges and $(1,\bar z)$ on their adjoints, the square
is twice the momentum in direction

$$
(1+|z|^2,\,2\operatorname{Re}z,\,-2\operatorname{Im}z,\,1-|z|^2).
$$

The four directions at $z=0,1,-1,i$ have row determinant $-16$.
Including the factor two gives $-256$. The two odd actions carry
$e^{i\pi/4}$ each, giving $i[Q_0^2,A]$ on the second action, exactly
the derivative along the doubled direction. BallAngles constructs a
smooth finite partition of centerRing and the divided tests.

For $|z|\le1$, $\|Q_0x\|\le8\|Nx\|$ and $\|Q_0P_e\|\le8\sqrt e$.
For $e\le1$, $\|NP_e\|\le2$. Thus the first variation on the input
band has norm at most $2(8(\|g\|_1+\|g'\|_1)+8\|g\|_1)$ for the
fixed normalized bump $g$. [OddBand.box](XuGap/OddBand.lean)
uses this full column, its continuity and the proved locality.
Compression on the output follows after the box bound.
For transfer $\tau>0$, the box widths $8\tau$ yield the first
variation bound $K\tau^{3/2}$ with the fixed
[oddPatchCost](XuGap/OddBoost.lean) $K$ of a divided test.
The outer graded action and [derivative](XuGap/ShellDerivative.lean)
then give

$$
\tau^{-1}\,16\sqrt e\,K\tau^{3/2}=16K e\sqrt{\tau/e}.
$$

Let $L$ be BallPartition.cost, the sum of $16K$ over the patches.
At $\tau=e4^{-j}$ the shell bound is $Le\,2^{-j}$.
[CenteredBand.recover](XuGap/RecoverCentered.lean) excludes the
remaining constant by the vacuum and locality argument.
[CenteredBand.sum](XuGap/CenterSum.lean) gives $2Le$.
The normalized bump radius satisfies $4f.\mathrm{rOut}\le1$.
[ShortTime](XuGap/ShortTime.lean) bounds the conjugation error by
half the centered norm. BallFamily.average_eq identifies the average
with the measured smear, giving $4Le$ for the original Hermitian contraction. Splitting
a contraction into its Hermitian real and imaginary parts costs
another factor two. Thus small_ball gives

$$
\|P_E(X-\langle\Omega,X\Omega\rangle\,1)P_E\|
\le 8L\,Er,\qquad 0<Er\le1,\qquad\|X\|\le1 .
$$

For fixed scaled separation $R$, the bump and the constant precede
quantification over the band, radius, vacuum, algebra and observation.
The bound includes every even projection in that algebra.
BallObservation.pos requires positive scaled energy. The endpoint
$E=0$ would follow directly from the vacuum projection and is
outside this theorem.

## Exact controls and decision boundary

I ran independent Python and SymPy 1.14.0 checks. Sixteen graded
matrix cases verified the twist, two Jacobi consequences, adjoint
inverse and resolvent sign. Ordinary commutation of the untwisted
variation with a remote odd generator failed in all sixteen.
For a noncommuting energy matrix and skew operator I checked
coercivity and the weighted pairing identity for both signs at
orders zero through eight. In 180 finite fermion charge tests all
four squares agreed with the Pauli contraction. Reversing the sign
of the second spatial coefficient failed 36 tests. The transfer
power and geometric tail agreed in 800 exact rational cases,
including $e=1$. The operator and domain argument above supplies
the infinite-dimensional justification.

D3 alone qualifies. A1, A2 and H1 must still realize the data of
EvenLocalBand on the common physical net at all required scales,
including the fixed separation margin, graph generation, domain,
translation and spectral laws. The uniform lift in D.3 remains a
separate obligation. This review assigns no construction credit
and establishes no mass gap.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 27 December 2026, 19:51:18 UTC.
