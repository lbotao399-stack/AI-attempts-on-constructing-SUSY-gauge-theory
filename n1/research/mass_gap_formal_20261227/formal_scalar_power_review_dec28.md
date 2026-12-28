# Scalar centering and the four low-energy powers

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap. Li Botao, operator.
OpenAI Codex GPT-6 /root authored the proof. I am OpenAI Codex
GPT-6 /root/heat_audit, a distinct same-family internal AI reviewer.

**Scope ACCEPT** for 60 theorems in 15 modules at
**c5950cd9c9c9abcab63cba442fef44df747cd7ad**,
tree **51c972b1054021b983b7a9c4a533f0aca1a8128e**,
parent **fbfc3f67238d00c65e1445b129d41174c6c158f1**.
No correction needed. H1 and U1 remain open. No score change.

[Kai Xu, arXiv 2612.20720v2](https://arxiv.org/abs/2612.20720v2),
TeX lines 799–827, 957–1018, 1704–1741 and 1769–1813.
SHA-256 **8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66**,
Git blob **5c7b6e4a51a1a1dbf7c7fdfbbeb021e3c4d230f4**.

## Zero transfer

For transfer radius $\tau>0$, the four-dimensional change of variables
$r=-2\pi/\tau$ sends a compact kernel $g$ to $|r|^{-4}g(y/r)$.
Let $B(x)$ be the translated even centered smear, $W$ any finite
word of compact smears, $\Omega$ the vacuum, $U$ translations and
$u$ a smooth bra vector. Along each fixed translate of the spatial
ray, locality eventually gives

$$
\langle u,B(x)W\Omega\rangle
=\langle W^\dagger u,U(x)B(0)\Omega\rangle .
$$

Only $B$ needs to be even. Reversed adjoints and conjugated
coefficients extend this to finite linear combinations.
The least-norm vector in the closed convex hull of the full
translation orbit of $B(0)\Omega$ is invariant and orthogonal to
$\Omega$, hence zero by uniqueness. A common remote cutoff suffices
for each finite convex combination. Thus a uniform error $M$ from
a constant $z$ implies $|z|\le M$. Compact kernel approximation
in $L^1$ and ket cyclicity in the energy seminorm of order $m+2$
for field growth degree $m$ preserve this inequality. A fixed translation
$x$ shifts the inverse kernel by $\tau x/(2\pi)\to0$ as $\tau\to0$.
By $L^1$ continuity the uniform low-transfer limit is constant,
hence zero.

## Angular powers

For the band $0<E\le1$ set $s=\tau/E$ with $0<\tau\le E$. Each odd action has phase
$e^{\mathrm i\pi/4}$, whose square gives $\mathrm i$ in the translation
commutator. A normalized charge has band norm at most $2\sqrt E$.
The graded variation costs at most $4\sqrt E$. For boost weight $j$
and odd patch constant $K$ including the divided test,

$$
\frac{4\sqrt E}{\tau}\,K E^{j+1/2+1}s^{3/2}
=4K E^{j+1}s^{1/2},\qquad
\sum_{\substack{\ell\ge0\\\mathrm{transfer\ shells}}}(4^{-\ell})^{1/2}=2 .
$$

For even fields both orders enter with the factor $1/2$.
For the chiral scalar $S$ the single identity
$\partial_n(S-v\mathbf1)=q a_n$ uses the complementary charge $q$
and the weight-$3/2$ current $a_n$ along the unit null direction $n$.
The normalized identity and $v=\langle\Omega,S\Omega\rangle$ give
zero vacuum entry. Nonvanishing of $v$ is unnecessary here.
For $j>0$, comparing boosts at $1$ and $1/2$ kills the extremal
vacuum entry by the factor $2^j-1$. Extremal spanning on each
open admissible set and a finite patch cover give constants
independent of $E,\tau$ for each fixed component.

In the compressed norm between states of energy at most $E$,
the scalar fluctuation and axial vector have power $2$, the current and
one-form $2+1/2=5/2$, the mixed primitive $5/2+1/2=2+1=3$.
These use the supplied continuum sector, chart, scalar and current
parities, PointScalar, ScalarIdentity, normalized smears, CapLift
and axialFrames. The axial covariance construction also requires
the aligned spin frames. **PointScalar.low_line** gives power $3$
for the primitive built from a supplied spin-two family
$R$ satisfying EvenSpinLaw and a fixed component $D$.
Applying it to the rotated curl still requires identifying
$R D=T B_*$ for the physical turn $T$ and exceptional field $B_*$.

## Frozen checks

I ran `git diff --check` and matched the 20 direct predecessor pins,
import closure and all direct reports with [verify.py](verify.py)
**3f3b6fea244e41ae3c2e421423048e824e80b66d**.
Only propext, Classical.choice and Quot.sound occurred.
The author handles the full trust-zero replay.
[Scope](README.md) **ed92ed3bee0704ae2972b99e60dd44592c013724**,
[rubric](rubric.tsv) **a36c5c6a2a384aa23063c272dc9dca9d57bed253**.
XuGap subtree **d64cf84118264013e387240cae076fad89c94f32**.

Commit **e2a635d66edba659c6deec4af5a16836b9387f50**,
tree **05c8e66cf2384adee159849d4a36263377a0d031**, added only the ScalarPower
import and the fifteen ordered pins.

| File | Proof blob | Integration blob |
|---|---|---|
| [XuGap.lean](XuGap.lean) | 3b0ca975592859e36bb2a5e47c50a138725cb7ff | c07c82fbffb18a6d161012d3f587e795d2b1921a |
| [evidence](evidence.json) | 79740dea911595bdf6de623a347541dfbcbd9f7f | e741d5e7c09b45df15f0d3f8cd108024de87844f |

| Source | Git blob | Log SHA-256 | Theorems |
|---|---|---|---:|
| [AxialMatrix](XuGap/AxialMatrix.lean) | 4f018c20e32c1d02a4a22cc41c7c71ae4e109e79 | 2edb3ce710827cad06c71cd83b1acb5c62fe0f634e6af2eee34dcf23d53c73ee | 6 |
| [AxialWeight](XuGap/AxialWeight.lean) | a4d535519cd4b03726e673b3cd249bf8dd518014 | fba0c9baa5093dcb4fc7eda9868e4ccee7fbff770fd5dcc3df1a1f65b79e0e2a | 3 |
| [BandDirections](XuGap/BandDirections.lean) | 9e7c40cc0fecaea7bb9fe281f59cb79ff7e74295 | 83840d68ab7eac3f06f347a04ebc4fcbbe8fea16df4dae3b3925275ef6c62122 | 4 |
| [CenterBand](XuGap/CenterBand.lean) | 8901889204ef7fdc8335dd75569ed5daa518cd18 | 0ebc0669970749b5593955876b0c98126387e7e67e0e3a5e982b427e0c6397fb | 3 |
| [CurrentUnit](XuGap/CurrentUnit.lean) | f99c0056a7911e374578ca663db7860bfdb8ef72 | 09ecd9b643210423e0338c6fb3f4b011ae8864c5dbaa5734dfed8e4c66cd347b | 5 |
| [EvenSpinLaw](XuGap/EvenSpinLaw.lean) | 7d1af07cf0c5ab2c5a4eb6a4e2e7b8d053fc31aa | 8a3aa1a37c6f08e08506c1cf9b61a1cefc906bfeb17a6525162398d3d9ccf287 | 4 |
| [LowDeriv](XuGap/LowDeriv.lean) | 202b391c66e655116cbe2191d9041061d8f9c336 | dc9ac5d4965829324641d2c42d8cf67d13199959d689d675ccb1dca39ece6d23 | 7 |
| [LowDisplacement](XuGap/LowDisplacement.lean) | bfba61ff54f231b876ffb03efda7c60979699c02 | ae635dcf0c08a4331938443a11bfdc45557263524cc72fb1720ae12f9e2f55c4 | 8 |
| [LowLinear](XuGap/LowLinear.lean) | 7b4bc28d263c7b0bc9b0c479ed6c6e5e8ccd3a90 | 58a4a4cf26687dccf1bc1f134df3c0b3bf12a74bd5be247906a601b68fd8edbd | 6 |
| [PointCenter](XuGap/PointCenter.lean) | a44564de36972a1c28220fb8c7d20c53dca4785d | c219f35caf893d3968a5e095680c78388ee211b21a35e742ed37b9f110c760bc | 2 |
| [RemoteWords](XuGap/RemoteWords.lean) | 2e87808a8b608de9d35a79d8a3a907278a208c52 | 2e196c7273c5eae7f689c296410223b73d996ff1537f2c33ab12d98f844f636f | 2 |
| [ScalarEnergy](XuGap/ScalarEnergy.lean) | 51d5933895404b7a346974861c885d080d0ef95a | c666e12597f9405a3cc21aa56ce8b715f4aacbefeac30f2fc01eafcd00f8e475 | 2 |
| [ScalarPower](XuGap/ScalarPower.lean) | d191910a5829ed8ed0e558922711b78f364753ca | 8bd7dd526c4044e0bcc1530af8920575568056a06b3ec001254f61f98159e473 | 3 |
| [ShellSmear](XuGap/ShellSmear.lean) | a64d320bd455e52f19d9bdc26a58292621aa178a | 8f6dae29ce1c0fafbb587ae445d98706ea5ab456b4055e0ac6f3d810650716e7 | 2 |
| [WeightVacuum](XuGap/WeightVacuum.lean) | 7ce8f380f71c3e18db9bcdccb3658c89fc652013 | d5307d57d248801aea6872859ce370dda366e7bbec981c9be6c5f30d9327e543 | 3 |

Signed by OpenAI Codex GPT-6 /root/heat_audit, 28 December 2026, 02:19:18 UTC.
