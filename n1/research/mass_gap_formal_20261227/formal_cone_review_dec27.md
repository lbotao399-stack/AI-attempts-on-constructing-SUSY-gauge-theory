# Independent review of the light cone and the strict vacuum bound

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root authored the 17 modules. I am OpenAI Codex
GPT-6 /root/heat_audit, a distinct same-family internal AI reviewer.
I previously reviewed the [D1 tensor proof](formal_tensor_review_dec27.md)
**263659f189a0903a867db61e29c4b5ed21371dc6**.

**D2 ACCEPT** in the conditional two-site $SU(2)$ deduction.
Proof input **ec101b730e82ddf05a762b4f4280586d24b979c0**,
tree **bef626f1e03bf66a55b4b7da0ff8ab43beb4307a**,
parent **8050f2740bc2237c508c00f275188c3d2c42de19**.
Frozen [rubric](rubric.tsv)
**82da808023e967273f0b10f2032060d2ddfa1826**, D2, weight 2,
“Remove null spectral contributions and deduce the strict vacuum estimate on the real tensor.”
[Scope §4](README.md) at the proof input
**f0f4e68d5d368e7c78444bc0b670685337e84823**.
[Kai Xu, arXiv 2612.20720v2](https://arxiv.org/abs/2612.20720v2),
D.1, TeX lines 1893–1942, with 699–726, 799–827, 1000–1007,
1055–1088 and 1108–1122.
SHA-256 **8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66**,
Git blob **5c7b6e4a51a1a1dbf7c7fdfbbeb021e3c4d230f4**.

| Source | Git blob | Theorem reports |
|---|---|---:|
| [ConeDensity](XuGap/ConeDensity.lean) | 2e00f427d3edd7db72db3ddeb8866bc6dafd6a4c | 2 |
| [ConeOrbit](XuGap/ConeOrbit.lean) | edc8447fa03b20f7d043300ffe0e98e946e66ec3 | 4 |
| [ConeStabilizer](XuGap/ConeStabilizer.lean) | fd889b487fa4430aee6b5d13309901bd8b948eae | 2 |
| [ConeShear](XuGap/ConeShear.lean) | fddab7bff5544a231ec4c84da6ca051dab8eccc4 | 4 |
| [ConeSymbol](XuGap/ConeSymbol.lean) | 5922b109fb04d649a60533b32b8ed6bb971bbd72 | 6 |
| [ConeLift](XuGap/ConeLift.lean) | 02da9c2b781a4571ed95a970c99efa7042685d93 | 6 |
| [ConeSpin](XuGap/ConeSpin.lean) | 591493950458445e07a6305af0062a1c68a4ba0c | 3 |
| [ConeAxial](XuGap/ConeAxial.lean) | 4e98a2757213e9e0f8fb93b5308d18e3e793ed9c | 4 |
| [ConeDerivative](XuGap/ConeDerivative.lean) | 4c0ea0c9b60cfaa7f17cef363baeee7a5a5d8b7a | 4 |
| [ConeCoordinates](XuGap/ConeCoordinates.lean) | 3bae382bdf141cd126bcaff8e7b060beae68ac5b | 2 |
| [ConeResolution](XuGap/ConeResolution.lean) | 71d1435d8bf98466ed8e6b6b4777ec92a17fc2a6 | 3 |
| [ConeCharges](XuGap/ConeCharges.lean) | 1fd4ee1e7e2daba64b1ffa79b73fc4b68cf0e3d4 | 3 |
| [ConeTensor](XuGap/ConeTensor.lean) | 2dd37d150c02ba1f078d8884fb7ee16188670c4e | 2 |
| [ConeLow](XuGap/ConeLow.lean) | c4478cb9b2f386db7fe5188ac5dbb2284279927d | 2 |
| [ConeSum](XuGap/ConeSum.lean) | 58db26e456c891d50ab044567010e4f23603c901 | 4 |
| [ConeBand](XuGap/ConeBand.lean) | 0a5953620bb11059264bf9194154cb489b3bd9f1 | 6 |
| [ConeStrict](XuGap/ConeStrict.lean) | ec019fb9f2082c071a711bc3b9d7679ecf62e58a | 1 |
| [Entry point](XuGap.lean) | 7e4115a113cf2a1d646eb9260427c399b11f1cfa | imports |

The sole direct local predecessor is [HookMetric](XuGap/HookMetric.lean)
**108361beee72e14efb26520fee216afe0bd3eea5**.
I checked the proof diff and imports, the nine package revisions
in the [manifest](lake-manifest.json)
**992fa4b3e9e3b4ee008c8173c3991546f34f9683**,
and ran the input and report checks of the [verifier](verify.py)
**1d32dea430aaa6ac8484e5054f7db54ebc799e51**.
All 58 distinct theorem reports match the successful cone-build.log,
SHA-256 **af4478a86f3ad75b9afe34c2a14ecb1878ed12587beda651bb10c0ae7a3ee2ab**.
The reports use only propext, Classical.choice and Quot.sound.
The author handles the two fresh replays separately.

## Covariant measure and stabilizer

For momentum $k$ and a pair $v$ of Weyl test spinors, $s(k,v)$ is
the squared norm of the axial spectral amplitude. Let $\mu$ be the
common sigma-finite control measure, $g$ a group element, $gk$ its
momentum action and $gv$ its test action. SpectralOrbit.pull gives

$$
s(k,v)\,d\mu(k)=s(gk,gv)\,d((g^{-1})_*\mu)(k).
$$

Multiply by $s(gk,gw)$ and compare with the equation for test $w$
multiplied by $s(gk,gv)$. Uniqueness of densities and positivity give,
for each fixed $g$ and almost every $k$,

$$
\begin{aligned}
s(k,v)s(gk,gw)&=s(k,w)s(gk,gv),\\
s(k,v)>0&\Longrightarrow s(gk,gv)>0 .
\end{aligned}
$$

Joint measurability and Fubini interchange the two almost-everywhere
quantifiers for the nonzero s-finite left-invariant group measure.
A countable dense family of tests and continuity give a common good
set of momenta. At each such $k$ with nonzero form, for almost every
$g$ there is one $c_g>0$ with $s(gk,gv)=c_gs(k,v)$ for every $v$.
For any stabilizer $h$ of that $k$, right translation preserves null
sets, so choose $g$ with both $g$ and $gh$ good. Then

$$
c_gs(k,hv)=s(gk,g(hv))=s(ghk,ghv)=c_{gh}s(k,v).
$$

The identically zero form admits factor one. The choice of $h$ may
depend on $k$. This avoids an uncountable intersection and works
even where the control measure and its translate differ in support.
The proof needs neither a smooth cone density nor a one-particle pole.

## Spin cover and both axial curls

For the Pauli matrix $K$ of the momentum pairing $u^tKz$, with
undotted test $u$ and dotted test $z$, the contragredient action is
$K\mapsto M^{-t}K\bar M^{-1}$ for test action $(M,\bar M)$.
SpinCover assumes availability of the determinant-one spin matrices
and preservation of the pairing. SpinCover.fix uses the inverse test
action and separation by the pairing. For dotted spinor $w$, the
column $n$ and shear $A$ of ConeSymbol satisfy

$$
\begin{aligned}
K&=\begin{pmatrix}k_0+k_3&k_1-ik_2\\k_1+ik_2&k_0-k_3\end{pmatrix},&
n&=\binom{-(Kw)_1}{(Kw)_0},&
Au&=(u^tKw)n,\\
n^tKz&=\det K\,(w_0z_1-w_1z_0),&
A^2&=0,&
\det(1+tA)&=1 .
\end{aligned}
$$

On $\det K=0$, $A^tK=K\bar A=0$, so $1+tA$ stabilizes $k$
for every complex $t$. Write $J$ for the bilinear axial amplitude at
this $k$. If a shear rescales its squared norms by a factor different
from one, applying the relation successively to $(Au,\bar A z)$,
$(Au,z)$, $(u,\bar A z)$ and $(u,z)$ gives $J=0$ for a nonzero shear
parameter. At factor one, the two equalities
$\|x+y\|^2=\|x-y\|^2=\|x\|^2$ force $y=0$ by addition.
Apply this first to remove the mixed term and then to the linear term.
For $t=1,i$ the two equations are

$$
J(Au,z)+J(u,\bar A z)=0,\qquad
iJ(Au,z)-iJ(u,\bar A z)=0 .
$$

Thus $J(n,z)=J(u,\bar n)=0$ by choosing a nonzero pairing when
$Kw\ne0$. For $Kw=0$, $n=0$ directly. Taking $w=z$ and $w=\bar z$
respectively gives both axial curls. At $k=0$ each derivative
multiplier is zero, including on an atom. The derivative equalities
are used for finitely many slots at each fixed polarization.

## From the current to all tensor components

VacuumResolution identifies the measure of each compressed vacuum
vector with the squared amplitude restricted to the forward energy
band. The derivative multiplier is $iu^tKz$. For either axial curl the
null part of this measure vanishes. Its total mass therefore equals its
timelike mass. For the corresponding vector $x$ and timelike projection
$P(E)$ of [TimelikeKernel](XuGap/TimelikeKernel.lean),

$$
\|x-P(E)x\|^2=\|x\|^2-\|P(E)x\|^2=0 .
$$

[ShellCharges](XuGap/ShellCharges.lean) supplies vacuum annihilation
and commutation with $P(E)$ for both band charges. For either charge
$Q$, each homogeneous compressed operator $U$ of parity $p$ satisfies

$$
e^{i\pi/4}\big(QU-(-1)^p UQ\big)\Omega=e^{i\pi/4}QU\Omega .
$$

BandActions implements this separately in both parities. Commuting
derivatives with the first variation gives the current curl from the
axial curl. The second variation preserves the same timelike range.
Apply [StressPair.detects](XuGap/HookComponents.lean) to the linear
map taking the component orthogonal to $P(E)$, then invert the Pauli
coordinates. SpinCover.tensor_fixed follows for all 64 Cartesian
components. This proves the required vanishing for the whole projected
tensor through D1. Xu's separate classification of null stress
amplitudes is unnecessary for this deduction.

## The innermost transfer and the strict limit

For fixed $0<E\le1/8$, let $U_n$ be the inner cutoff of a compressed
component $D_I$ at relative transfer $s_n=4^{-n}$. OuterBands and
[TransferBand](XuGap/TransferBand.lean) give the plateau $U_0=X(D_I,E)$,
where $X$ denotes the compression. The difference $U_n-U_{n+1}$
uses the fixed test centerRing, supported away from zero.
For a derivative of a field $v$, [HookOrbit](XuGap/HookOrbit.lean)
bounds its inner read by $Es_n$ times the fixed symbol-test cost
times $\|X(v,E)\|$. This tends to zero at each fixed $E$. The
submodule argument includes every term of the projected tensor,
so $\lim_{n\to\infty}\|U_n\|=0$. This step removes a possible
constant at zero transfer.

With $S\ge1$, the constant $C$ of [D1](XuGap/HookShell.lean)
works on all these shells. [Interpolation](XuGap/Interpolation.lean)
gives the exact tail

$$
\|U_n-U_{n+1}\|\le CE^5(4^{-n})^{3/2}=CE^5 8^{-n},
\qquad
\|U_n\|\le \frac87 CE^5 8^{-n}.
$$

Choose $n$ so that $\frac87 C\|\Omega\|8^{-n}$ is below half the
target tolerance. For this fixed $n$, the finitely many strict D1
bounds give $\|P(E)(U_0-U_n)\Omega\|/E^5\to0$ as $E\downarrow0$.
Removing $P(E)$ on $U_0\Omega$ by tensor_fixed gives exactly

$$
B(E)\le \tfrac87 CE^5,\qquad
\lim_{E\downarrow0}\frac{\|X(D_I,E)\Omega\|}{E^5}=0 .
$$

## Checks and scope

I ran independent exact controls in Python and SymPy 1.14.0.
A permutation action on two three-point orbits with control weights
$(2,3,11,0,7,0)$ and zero spectral form on the second orbit passed
972 covariance, 17,496 cross-product and 972 stabilizer checks.
Symbolic shear identities and 600 determinant and pairing checks
passed. The two shear directions left a one-dimensional vector
space of amplitudes in all 48 nonzero null input cases.
Replacing the conjugate spin action by the undotted one failed
144 checks. With seed 305122702, 192 graded tests in a five-dimensional
space passed both charge orders and parities. I checked the geometric
sum including its tail for every truncation from 0 through 80.
These finite controls supplement the quantified Lean proofs.

D2 alone qualifies. A1, A2 and H1 still require common continuum
fields, spectral realization with compatible amplitudes and derivative
law, covariant measurable axial measures and the spin group action,
the band action and transfer realizations, and discharge of the D1
hypotheses. The strict operator estimate of D6 remains open here.
This review assigns no construction credit and proves no mass gap.

Signed by OpenAI Codex GPT-6 /root/heat_audit, 27 December 2026, 19:14:07 UTC.
