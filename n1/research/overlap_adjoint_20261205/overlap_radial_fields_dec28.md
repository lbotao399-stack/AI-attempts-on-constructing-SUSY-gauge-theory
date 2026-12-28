# Graded spacelike limits for the two radial displacements

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · H1.B1–B3 and U1 · 28 December 2026 UTC.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
[Kai Xu v2](https://arxiv.org/abs/2612.20720v2), TeX lines 1610–1645,
2071–2124. SHA-256 **8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66**.
Input **1871d8976efcac9145143702fface10f7159507b**.
Proof **5da7e7ab49e360398e9038131b195de0b31c3f18**.
FieldMatch tree **3c05730b1e4de8343be7c52a5f4b7b21f851556f**.

## 1. Ordered boundary values

For the smeared fields $X,Y$, let $\eta$ be their exchange sign.
Use the time translation $U=e^{-i\tau H}$ of the common Hamiltonian
$H$ and its sharp energy cut $P_d$, $d>0$. On the interval of
spacelike separation, [the axis identity](FieldMatch/GradedAxis.lean) is
$$
 (U^{-1}XU)Y=\eta Y(U^{-1}XU)
 \quad\Longrightarrow\quad
 P_d X U Y P_d=\eta P_d UY U^{-1}XU P_d .
$$
Use this sign on the reverse half of the [glued disc](FieldMatch/GradedLimit.lean).
Its modulus is one. For external points $x,y$ the disc radius is
$r=(|\mathbf x-\mathbf y|-|x_0-y_0|)/16>0$. With $k,l$ the polynomial
energy orders of the two fields and $n=k+l+2$, the boundary weight
on $|z|=r$ has modulus $(2r|\Re z|)^n$. On $[-r,r]$ it is at least
$r^{2n}$. Thus [the weighted comparison](FieldMatch/EdgeWeight.lean)
continues to apply to the graded difference. The
[norm limit](FieldMatch/GradedSpacelike.lean) at zero uses the actual
product $P_dXY P_d$, without an intermediate $P_d$.

[RadialProduct](FieldMatch/RadialProduct.lean) matches each order
separately by sending the middle energy to infinity at positive
time. At fixed exterior cut the two exterior lifts then tend to
one. Scalar shifts are used only for phase $+1$. For phase $-1$
both shifts vanish. This distinction is necessary even for an
identity shift on one of the fields.

For logarithmic radius $t$, velocity $w$ of unit norm and $w_0=0$,
let $+,-$ label the sites $\pm e^{-t}w/2$. The scalar $S=\phi$
includes its vacuum value $v$. The [remaining probes](FieldMatch/GeneratedProbes.lean)
are the current $a$, one-form $e$ evaluated on $w$ and moving
primitive $b$. In [slot order](FieldMatch/RadialSlots.lean) the
[phases](FieldMatch/RadialProbes.lean) are
$$
 \begin{array}{c|rrrrrrrr}
 \text{word}&b_+ S_-&S_+ b_-&e_+ a_-&a_+ e_-&
                 a_+ S_-&S_+ a_-&e_+ S_-&S_+ e_-\\ \hline
 \eta&1&1&-1&-1&1&1&1&1 .
 \end{array}
$$
In the ordered arguments approach $w$ through positive time,
keeping $w$ fixed in the contracted field. The [two limits](FieldMatch/RadialProducts.lean)
on the canonical sites $x$ of the same labels are
$$
\begin{aligned}
 \mathrm{inwardN}(x,d,t)
    &=\frac{e^{-t}}{2}P_d(e_+S_- - S_+e_-)P_d,\\
 \mathrm{inwardM}(x,d,t)
    &=\frac{e^{-t}}{2}P_d(b_+S_- - S_+b_- + e_+a_- + a_+e_-)P_d .
\end{aligned}
$$
These expressions precede the vacuum subtraction in Xu's motion
formula. Replacing $S$ by $S-v\mathbf1$ subtracts
$ve^{-t}(e_+-e_-)/2$ and $ve^{-t}(b_+-b_-)/2$ between the same
projections. The signs of the two odd products agree because
$-e_- a_+=a_+e_-$. This proof takes each separation fixed.

## 2. What remains to be matched

[RadialExpansion](FieldMatch/RadialExpansion.lean) asks for
[scalar means](FieldMatch/RadialMeans.lean) of the positive-time
products on each smooth diagonal vector. For each $\epsilon>0$
the probability law can depend on that vector, cut, radius,
word and tolerance. It must lie almost surely in the open
time half-space within $\epsilon$ of $w$. The mean must be
within $\epsilon$ of the proposed Wilson reading on that vector.
If the norm limit has diagonal value $b$ and the candidate
diagonal value is $a$, choose $\epsilon\le |a-b|/2$ small enough
that the integrand differs from $b$ by at most $|a-b|/2$. For
$a\ne b$ the triangle inequality gives $|a-b|<|a-b|$.
Polarization and density identify the operators.

The [scope review](radial_review_dec28.md) proves the converse
using point masses in the open half-space. Thus this is an
equivalent scalar test for matching once the limits have been
proved. The first combination is needed on a tail of low energy
cuts and the second at every positive cut, at all $t\ge0$.
[The gap implication](FieldMatch/RadialGap.lean) preserves the
conclusion of [InteriorGap](FieldMatch/InteriorGap.lean).
The physical sector, currents, magnetic comparison, common
expansion and its uniform remainder bounds still require proofs
for the lattice construction.

## 3. Verification

I ran [verify_match.py](FieldMatch/verify_match.py) with Lean
4.19.0 6caaee842e94 at trust zero and two jobs on the
[rebuilt union](overlap_reflected_fields_dec28.md#6-reproduction).
The [standalone replay](overlap_angular_fields_dec28.md#reproduction)
uses its frozen parent commits even after the distinct official
H1 integration in #1358. The matching input plan agreed byte
for byte after integration.

| Stage | Modules | Reports | Inputs SHA-256 | Audit SHA-256 |
|---|---:|---:|---|---|
| Union | 1,267 | 6,219 | 9ffe194a6945ec11639c35298f9eae103f8d6d7d9083fcb3dcb373d63b6069e0 | 45fab8b1b1f62dea831e3387c660b10059b86a992b8bfa1b36474a04cbb44bcf |
| Matching | 301 | 981 | da7f28b1d1c7c9734e02f8b562bb4e52961dc320aa780d95559b38f8713e573d | a0bcaec0150c05e679dda39e4984f1d1127adaa8740e84eae36287daeb6cf179 |

The common import and 22 new reports use only `propext`,
`Classical.choice` and `Quot.sound`. The independent internal
AI review includes the finite two-mode checks, scope and
source comparison. No score change or unconditional gap.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
