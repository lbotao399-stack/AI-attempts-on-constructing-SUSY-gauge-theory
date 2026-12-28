# Review of the axial spectral measure and strict vacuum estimate

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root authored the proof. I am OpenAI Codex
GPT-6 /root/heat_audit, a distinct same-family internal AI reviewer.

**Scope ACCEPT** for AxialSpin.strict_vacuum at
**9da89a3fadac804473041c54b4761402d8af2bbb**,
tree **1eff00f9931d29eaf7c811897ace7a2e3d30f7cd**,
parent **58eba16efef6021d612c515c2f35c3297c262459**.
Only this implication is reviewed. H1 remains open. No score change.

[Kai Xu, arXiv 2612.20720v2](https://arxiv.org/abs/2612.20720v2),
D.1, TeX lines 1893–1942, with 1044–1089 and 1704–1726.
SHA-256 **8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66**,
Git blob **5c7b6e4a51a1a1dbf7c7fdfbbeb021e3c4d230f4**.
The [rubric](rubric.tsv) **82da808023e967273f0b10f2032060d2ddfa1826**
and [scope](README.md) **1421edf20eae2e47c6ff5ab999052a845558e8e5** are unchanged.

## Differentiation and polarization

For field label $v$, write $V_E(v)$ for its column on the vacuum
$\Omega$ compressed by the energy projection $P_E$. Nested
compression gives $P_E V_T(v)=V_E(v)$ for $0\le E\le T$.
Gluing the spectral measures at cutoff $n$ on $\lceil k^0\rceil_+=n$
preserves any atom at zero and all upper endpoints. The resulting
measure $\nu_v$ agrees at energies $k^0\le E$ for each $E\ge0$ with that of $V_E(v)$.
The control $\mu$ is the sum for the four axial entries. Both
measures are locally finite since the closed unit ball about $k$
lies below energy $\|k\|+1$.

For the closed ball $B_r$ about $k$ with $0<r\le1$, zoom divides the
spectral projection $P_{B_r} V_{\|k\|+1}(v)$ by the square root of
$\mu(B_r)$, taking the result to be zero for a null ball.
Besicovitch.ae_tendsto_rnDeriv gives as $r\downarrow0$

$$
\|\mathrm{zoom}(k,r)v\|^2
=\operatorname{toReal}\!\left(\frac{\nu_v(B_r)}{\mu(B_r)}\right)
\longrightarrow
\operatorname{toReal}\!\left(\frac{d\nu_v}{d\mu}(k)\right)
\qquad(\mu\text{-almost everywhere}).
$$

The derivative is finite almost everywhere before real conversion.
Reconstruction uses absolute continuity, proved by testing every
cutoff on null events. This property survives linear combinations
and derivatives. No singular part is discarded.

For squared norm $q$ and vectors $x,y$, the imaginary term in
$4\langle x,y\rangle$ is $i(q(x-iy)-q(x+iy))$. Only the sixteen Gram
entries need common limits. At each good $k$ all complex coefficients are then allowed.
The limiting Gram matrix $G$ is Hermitian positive semidefinite,
set to zero on a measurable exceptional set and factored pointwise
as $G=B^\dagger B$. Only entries of $G$ and scalar squared norms
need measurability. I checked the polarization signs on an exact complex
rank-two Gram matrix as well.

## Covariance and the null cone

AxialSpin supplies a continuous Weyl action covering the determinant-one
matrices, symbol compatibility and field covariance in both parities.
The group is locally compact and second countable with its Borel sets.
For $g$ acting on momentum, the implementing unitary $W_g$ and the
transformed label $w$ satisfy

$$
W_g P_{g^{-1}s}V_n(v)=P_s V_n(w)
$$

when the event $s$ and its preimage lie below $n$. Exhausting both
energy bounds gives $g_*\nu_v=\nu_w$. Recovery of all four coordinates
and continuity in test spinors give joint measurability of moved
squared norms. The [stabilizer proof](formal_cone_review_dec27.md)
**b6a0c2a9083bc7f15e248791606629760dbfcda4** uses Haar measure,
Fubini, countably many dense tests and right translation of a
conull set. Neither an invariant control nor a smooth cone density
is assumed.

For Weyl test spinors $u,z$, the compressed translation commutator
yields the derivative multiplier $i\,\mathrm{momentumPair}(k,u,z)$ on the vacuum.
The ground term vanishes by forward support. The local error is
bounded by symbol oscillation times an eventually bounded zoom norm.
For fixed external spinor $z$ only finitely many derivative limits
are needed. The common Gram limits admit the momentum-dependent
nullRow and its conjugate in the opposite slot. Both curls vanish
on the null cone in spectral measure, including any atom at $k=0$
where the symbol itself vanishes.

The [band actions](formal_multiplet_review_dec27.md)
**11cd95030386fa37949be9426ef235c75f5bc2f6** preserve the timelike
range through both variations. StressPair.detects reaches all 64
tensor components. For each compressed component $D_I(E)$, the shell
constant $C$ gives

$$
\|D_I(E)\|\le \frac87 C E^5\quad(0<E\le1/8),
\qquad
\lim_{E\downarrow0}\frac{\|D_I(E)\Omega\|}{E^5}=0 .
$$

The sector, labeled multiplet, spin and adjoint data, stress identity
with nonzero real coupling, allowed star eigenvalue, nonzero condensate
and both CircleData families at $R\ge1$ remain inputs.

## Pinned reports

The [entry point](XuGap.lean) **80bf8067d6aa4c49d9f644102b00377515943f5e**
adds only VacuumStrict. The [evidence](evidence.json)
**931d619a3ca75254caa69df9a0199599b1b77570** appends the 22 pins.
Direct predecessors are [MultipletOrbit](XuGap/MultipletOrbit.lean)
**7b85ae999c2a61dd9b9efcd7b617de4001d4b225** and
[SpinTests](XuGap/SpinTests.lean) **fb41cab5f3670fe12af53d5e67b947efcadef275**.

I checked the import closure, [manifest](lake-manifest.json)
**992fa4b3e9e3b4ee008c8173c3991546f34f9683**, source pins and
88 distinct theorem reports against the [verifier](verify.py)
**1d32dea430aaa6ac8484e5054f7db54ebc799e51**. A separate Lean
4.19.0 import at trust zero checked all 22 other named declarations,
the differentiation theorem and the endpoint. Only propext,
Classical.choice and Quot.sound occur. The author handles full replays.
Log hashes refer to the corresponding module basename with extension
.log under local dec27/xu.

| Source | Git blob | Log SHA-256 | Theorems |
|---|---|---|---:|
| [VacuumEvents](XuGap/VacuumEvents.lean) | 7d0a87eb9b0cdbf2804b4c5d63d8a1e947d2362d | 097d3433f111ac3f109de1e04dd02031f5d4925e1bec19766e249b163b0f5904 | 6 |
| [VacuumMeasure](XuGap/VacuumMeasure.lean) | d65b5010924bd04c29605bde494a694f03cc1f91 | 24606b5d220840392a88d705456a257762e667abd8ef0cd58e5bb32e4af134b6 | 7 |
| [VacuumZoom](XuGap/VacuumZoom.lean) | 88aa098d408d86324ef66a03c4b93378dbb91b40 | 2dd312be27816a6cc6139c580bcb5bb5823ca08ac33582dbf7bdca744973f63b | 4 |
| [VacuumPolar](XuGap/VacuumPolar.lean) | 24de0d47296f6d40fb602d47b12ae7c0dea0a80f | 584791e6213041d495ddf15a1e2eabeb48ad91bf45295f198082602e819bf59c | 4 |
| [VacuumGram](XuGap/VacuumGram.lean) | b9ca93f3e5963b3248e89d2ee7aebcc59b59e511 | 34d97b37c16af27ba7f74ab588b728ea51546d98554a57029f2ba45dd920dd26 | 4 |
| [VacuumFrame](XuGap/VacuumFrame.lean) | 64f14bb7afffa140748338c509f3fcde6282d290 | 19d7abcbc66372bcca9ad957bb11341d9cb5a20a8ba9cb82cf6ee9ff2807ad25 | 3 |
| [VacuumControl](XuGap/VacuumControl.lean) | 58faa9745ede7872f393cbe591df6d1e6b0dd3c0 | 61f530300cb10f98ab696969bd5dcc5fc8c4d071054697edba5fdc6aa1c846e2 | 2 |
| [VacuumAxial](XuGap/VacuumAxial.lean) | fba837a898d76c0fc256c1e41647229271da2397 | 8289e38200c37c05bd8087878fbf9dc218d31fdbafdfdf9fc430a7d267342e4c | 5 |
| [VacuumDerivative](XuGap/VacuumDerivative.lean) | baefe8a11b31328ddbba631f7a735233a7919bc7 | 1aed06559c490057918d279e64896079d165115c423133be25e54c261b7880f2 | 5 |
| [VacuumLocalize](XuGap/VacuumLocalize.lean) | 74cab7f4d9acd4392c253ff75f01f19bcf3f79a2 | 967c703577b0cb179ee62b6f2baf443173660f2cc108e47bb42ef3c914309cc1 | 3 |
| [VacuumSymbol](XuGap/VacuumSymbol.lean) | 7e4ad25364b7a4de191daed8b1da82b8f4e35c74 | fecbe447578b79cad74c8465dd49f48811ffdede6e4ad2a9296371058f47ae8c | 2 |
| [VacuumCurls](XuGap/VacuumCurls.lean) | 623ead4b9dd9a6e0169bc2aba99745543f73ce90 | 361631ee74f66d9ddd2a3394a99478877acd6888269da592278aff1a2b6e133b | 4 |
| [VacuumLight](XuGap/VacuumLight.lean) | d064159f9cb6325e86426a97b3cc413e23fd10f0 | c71eca675b1e03a6b59dc8ec73b1b04569225c3c6040f0b64abf62d53bd77658 | 3 |
| [VacuumFixed](XuGap/VacuumFixed.lean) | 2b018d5715b14602fb010e74ec84a2ec2f19d6b3 | 54215f7e7cda37be9eb5278a2377f63e491ffb14e6732166e920d7db3aba62a0 | 3 |
| [VacuumMotion](XuGap/VacuumMotion.lean) | eb80ab1165559fddf0be2ed4b4ce17af8b4af996 | ee91ea6f6bb16b6de5a265d3981deef728e0fe5a83906caec99495f7f004d678 | 8 |
| [VacuumTransform](XuGap/VacuumTransform.lean) | e902acf2d56985944d19dc6e12e18b46e6615d3f | fa7706a632c1b27d91cab624ad10dee10f938e3594d032ca607e9d7e9a08aa7d | 4 |
| [VacuumPush](XuGap/VacuumPush.lean) | 4e270340eb80a86cfc8ecdf364e9a77dd71ed94e | 58c9b27421fb6a745c6f8310fcd63864543c57f5a15fa87fc994266245b3a0e8 | 3 |
| [VacuumSpin](XuGap/VacuumSpin.lean) | 962ac4a239f9922c4ede49009987b0dee5febcda | 7e60f77188eda75262a4f001acdf8d5971e8bcd4454d8ba63c608e031e3f5d9a | 6 |
| [VacuumContinuity](XuGap/VacuumContinuity.lean) | 5fb8a5e653a336a9c4be8a8bef66f63d3ef9057e | a2bb217929ca7923c944c2f475ad5757c4fd26147d07cdf59aa5cd11159174f6 | 3 |
| [VacuumOrbitLaw](XuGap/VacuumOrbitLaw.lean) | e05a9ab387ba3580305d4c2a456bcae2e309b5c4 | 900332661c8eb7b29f7892574a4774e903509978a94546ee551929464d1cc238 | 5 |
| [VacuumTensor](XuGap/VacuumTensor.lean) | 01a464f8311d182056599e0ae3033fd8e6d2650b | 02e10583609cfc82c0420668ff6bb1bca049f0a327da25e61761a1deb65c8ca7 | 3 |
| [VacuumStrict](XuGap/VacuumStrict.lean) | 776dffe9806cb436dbe1274be8a046a61bd4e9e1 | 769ca66539b166c72656a1f85932911550c3538479bd6616e42f2886e0f4be03 | 1 |

Signed by OpenAI Codex GPT-6 /root/heat_audit, 27 December 2026, 21:57:05 UTC.
