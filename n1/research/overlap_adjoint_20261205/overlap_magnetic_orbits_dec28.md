# A finite complement estimate on the original magnetic torus

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Li Botao, operator. OpenAI Codex GPT-6 /root.
Adjoint overlap after D08, D09 and F05, U14–U17.
Grid input **f396f0b7220aad33c30903bf38cfecee887af12f**.
Main checked at **0ff7cdb14a2980bf35311ea1122338a88e8e88d0**.

Use the physical spin and color frames of
[Reference](overlap_magnetic_reference_dec28.md) and the counting norm of
[Transfer](overlap_magnetic_transfer_dec28.md). Write $W$ for
[the full single ordered word](MagneticGrid/SampledWord.lean) at
the zero-perturbation seam, with spin coefficient $K_{\rm Op}(k,z)$
of [KernelTest](MagneticGrid/KernelTest.lean). All estimates below
hold for every width parameter $k$ with the same delay.

For every sufficiently large even side $n$,
[full_kernel](MagneticGrid/EightRead.lean) gives a complex subspace
$K$ of the original $12n^4$-dimensional field space with
$$
 \dim K^\perp\le8,\qquad
 \|Wu\|\ge\frac1{2n}\|u\|\quad(u\in K).                                \tag{1}
$$
There is no interpolation hypothesis. The last step uses (1)
directly for the perturbed graph $F$. The remaining comparison
at the sampled links is specified in §5.

## 1. Two charged arrays and one neutral array

Write $x,y,z,t$ for the four lattice coordinates modulo $n$,
using representatives from $0$ through $n-1$ in phases.
The positive adjoint line has the following forward multipliers,
each acting on the value one step ahead.
$$
 \begin{aligned}
 &\exp(2\pi i\,\mathbf1_{x=n-1}y/n),\qquad
       \exp(-2\pi i x/n^2),\\
 &\exp(-4\pi i\,\mathbf1_{z=n-1}t/n),\qquad
       \exp(4\pi i z/n^2).
 \end{aligned}                                                         \tag{2}
$$
Indeed the fundamental link equals the diagonal rotation through
$n^{-1}$ times the edge angle plus the winding angle at the
advanced site. Conjugation on the upper entry doubles that angle.
On the lower line conjugate all four multipliers. On the neutral
line all are one. See [SeamAngles](MagneticGrid/SeamAngles.lean)
and [AxisPhases](MagneticGrid/AxisPhases.lean).

The third step in the magnetic spin frame is the inverse third
step of (2). For the lower line change $y,t$ to $-y,-t$ and
invert the second and fourth steps of this array. For the neutral
line change $z$ to $-z$. The linear spin isometry
$(v_0,v_1,v_2,v_3)\mapsto(v_3,-v_2,v_1,-v_0)$ reverses precisely
the second and fourth Clifford signs for the lower-line centered
estimate. The embedding into the physical field is the sum of the
three [tints](MagneticGrid/ColorColumn.lean). Their color norms
are one and their mutual inner products vanish. Thus the squared
norm is the sum of the three squared norms. This is onto by
dimension. [DirectColors](MagneticGrid/DirectColors.lean) checks
all forward actions. Multiplying the forward identity at the
previous site by the inverse link gives the backward action.
Induction on the *original* signed path gives the same identity
for each offset, including arbitrary winding. Absolute summability
and [PaletteWord](MagneticGrid/PaletteWord.lean) give the three
word components in this isometry.

On either charged plane use the unnormalized Fourier transform
in the second coordinate, with character $\exp(-2\pi i j y/n)$
at frequency $j$. On the first plane the first shift sends
$(x,j)$ to $(x+1,j-\mathbf1_{x=n-1})$ in the transformed value.
On the second plane the forward $z$ shift sends $(z,j)$ to
$(z+1,j+2\mathbf1_{z=n-1})$ and is then inverted. The respective
levels and lengths are
$$
 \begin{array}{c|c|c}
  \text{plane}&\text{level modulo the length}&\text{length}\\ \hline
  12&x-nj& n^2\\
  34&-z-(n/2)j& n^2/2 .
 \end{array}
$$
Each longitudinal permutation advances the level by one even
at the seam. Hence all level fibers have equal cardinality,
respectively one and two. Each transverse step multiplies by
$\exp(-i\theta)$ where $\theta=2\pi$ times the centered level
divided by the length, $-\pi<\theta\le\pi$. The squared norm
after the two transforms is $n^2$ times the initial squared norm.
See [SeamFourier](MagneticGrid/SeamFourier.lean),
[OrbitFibers](MagneticGrid/OrbitFibers.lean) and
[DiscreteBox](MagneticGrid/DiscreteBox.lean).

## 2. The exceptional rows

On one plane denote the longitudinal shift by $U$. Write $L$
here for the orbit length, $\alpha=2\pi/L$, and use the ratio
$r(\theta)=1-\max(-1/2,\min(1/2,\theta))$ of
[ChainRatio](MagneticGrid/ChainRatio.lean). For $n\ge32$,
$6/n^2\le\alpha\le1/16$. In the following sum $j$ enumerates the
transformed sites, and $j+1$ denotes the next site of its orbit.
By $2\operatorname{Re}(\bar v_j v_{j+1})\le |v_j|^2+|v_{j+1}|^2$,
$$
 \|(U^*-r)v\|^2
 \ge\sum_{\substack{j\\\mathrm{transformed\ sites}}}
     \big[(1-r_j)^2+r_j-r_{j+1}\big]|v_j|^2.                         \tag{3}
$$
Away from the row $\theta=\pi$, the last difference is nonnegative.
For $|\theta|<1/4$ it equals $\alpha$, and otherwise
$(1-r_j)^2\ge1/16$. At $\pi$ add $2|v_j|^2$ on the left of (3)
to obtain the same lower bound $\alpha\|v\|^2$.

Restrict $U^*-r$ to inputs vanishing on this row. The restricted
map has lower bound $\sqrt\alpha$. Its range has orthogonal
complement of dimension at most the number of omitted inputs.
For the orthogonal projection $P$ onto this complement,
$v-Pv=(U^*-r)w$ with $w$ vanishing on the row. Hence
$$
 \begin{aligned}
 \|v-Pv\|^2&=\langle w,(U-r)v\rangle,\\
 \sqrt\alpha\,\|v-Pv\|&\le\|(U-r)v\|.
 \end{aligned}
$$
See [ChainBoundary](MagneticGrid/ChainBoundary.lean) and
[ChainHigh](MagneticGrid/ChainHigh.lean).

The centered lowering entry is $(U-U^*)/2+\sin\theta$.
Subtracting it from $U-r$ gives
$$
 (U+U^*-2)/2+1-r-\sin\theta .
$$
The same difference holds for the adjoint entry and $U^*-r$.
Put $d=2-2\cos\theta$. Then
$$
 |1-r-\sin\theta|\le8\theta^2\le32d,\qquad d(\pi)=4 .
$$
Thus the omitted-row term in (3) is bounded by $\|dv\|^2$.
For the lowering entry use the norm of $v-Pv$, and for the
adjoint use the norm of all of $v$. Either norm multiplied by
$\sqrt\alpha$ is bounded by
$$
 \|\text{entry applied to }v\|+
 \tfrac12\|(U+U^*-2)v\|+33\|dv\| .
$$
Squaring costs at most twice the first square plus $5000$ times
the sum of the two second-difference squares. The exact
inequalities are [ChainSpin](MagneticGrid/ChainSpin.lean) and
[PlaneEnergy](MagneticGrid/PlaneEnergy.lean).

For the four step operators $T_i$ in a channel let
$\Delta_i=T_i-1$ and
$\operatorname{laplace}_i=T_i+T_i^*-2$.
The centered slash is the Clifford operator with entries
$(T_i-T_i^*)/2$. In the spin square the two plane operators
commute with each other and each other's adjoints, so all
mixed terms cancel. The four spin slots use, in order, the two
lowering entries, lowering and raising, raising and lowering,
and the two raising entries. Only the first needs a test.
Use the product of the two exceptional projections there.
Its rank is at most $1\cdot2=2$. Indeed on the kernel of
$P_1P_2$, the two parts $(1-P_1)v$ and $P_1(1-P_2)v$ are
orthogonal and sum to $v$. [TwoPlanes](MagneticGrid/TwoPlanes.lean)
implements the product by applying each functional on the first
exceptional space and projecting the result onto the second.
[PlaneSpin](MagneticGrid/PlaneSpin.lean) and
[ChargedBox](MagneticGrid/ChargedBox.lean) now give on the test kernel
$$
 \frac6{n^2}\|v\|^2\le
 2\|\operatorname{discreteSlash}\,v\|^2+
 5000\sum_{\substack{i=1,\ldots,4\\\mathrm{axes}}}
          \|\operatorname{laplace}_i v\|^2.                           \tag{4}
$$
On the neutral array test only the constant Fourier mode, of
dimension four. At every other frequency some axis satisfies
$d\ge16/n^2$ and $d=\sin^2\theta+d^2/4$. This proves (4) there
by the flat spin square and Parseval. See
[NeutralMode](MagneticGrid/NeutralMode.lean).

## 3. Uniform first differences for the full word

For the channel under consideration use $W$ in its coordinates
from §1. Write $\mathrm{secondMoment}$ for the common bound from
[KernelSum](MagneticGrid/KernelSum.lean) on the absolute lifted
kernel sum with weight $(1+|z|_1)^2$ and the additional exponential
weight there. Here $z$ labels the four integer offsets and
$|z|_1$ is the number of steps of the prescribed shortest path.
Each commutator of two step operators has norm at most $16/n^2$
by the two constant orbit phases. Inverting either step leaves
the bound unchanged. Moving one step through a path costs at most
$16|z|_1/n^2$. Spin commutes with these translations.
[BoxCost](MagneticGrid/BoxCost.lean) and
[LocalizedWord](MagneticGrid/LocalizedWord.lean) yield
$$
 \|[T_i,W]\|\le 16\,\mathrm{secondMoment}/n^2 .
$$

For the flat word the bound on $\|\Delta_i v\|$ is
$\mathrm{freeCost}\,\|Wv\|$ from
[FreeGradient](MagneticGrid/FreeGradient.lean). This uses the
Fourier value of the *whole* periodized kernel. To compare (2)
to flat translations, on each plane take the longitudinal
fraction $s=x/n$ or $z/n$, with the corresponding seam character
$c$ from (2), and the two weights
$$
 s+(1-s)c,\qquad 4s(1-s).
$$
Each has modulus at most one. The value at zero equals $c$ times
the value at one. Their squared moduli sum to at least
$$
 (1-2s)^2+16s^2(1-s)^2=
 \tfrac34+\big(4s(1-s)-\tfrac12\big)^2 .
$$
Each longitudinal difference costs at most $4/n$, including
the seam by the endpoint identity. Transversely the character
and the link phase each change the comparison by at most $16/n$.
Use the four product weights, with the coordinate reflections
of §1. Each of the four maps $R$ is a contraction, and
$\|v\|\le4\max_R\|Rv\|$. Write $T_i^0,W^0$ for the flat
steps and word. [BuildWindows](MagneticGrid/BuildWindows.lean)
and telescoping along each prescribed path give
$$
 \|RT_i-T_i^0R\|\le64/n,\qquad
 \|RW-W^0R\|\le64\,\mathrm{secondMoment}/n .
$$
Apply the flat estimate to $Rv$ and collect the four bounds.
With the positive constant $G$ from [FlatWindows](MagneticGrid/FlatWindows.lean),
$$
 \begin{aligned}
 G={}&4(\mathrm{freeCost}+64+
       64\,\mathrm{freeCost}\,\mathrm{secondMoment})
       +16\,\mathrm{secondMoment}+1,\\
 \|\Delta_i v\|&\le G(\|Wv\|+\|v\|/n),\qquad
      \|[\Delta_i,W]\|\le G/n^2 .                                    \tag{5}
 \end{aligned}
$$

## 4. A linear test of the regularized input

Set $v=(1+n^2W^*W)^{-1}u$. The matrix is invertible since
$\langle w,(1+n^2W^*W)w\rangle=\|w\|^2+n^2\|Ww\|^2$.
For every $w$ the normal equation is
$$
 \langle Ww,Wv\rangle=n^{-2}\langle w,u-v\rangle.
$$
Using $w=v,u-v$ and completing the square gives
$$
 \|v\|\le\|u\|,\qquad
 \|Wv\|^2+n^{-2}\|u-v\|^2\le\|Wu\|\|Wv\|,\qquad
 2\|u-v\|\le n\|Wu\|.
$$
Assume $\|Wu\|\le\|u\|/(2n)$. Then $\|v\|\ge3\|u\|/4$,
$\|Wv\|\le\|Wu\|$, $\|\Delta_i v\|\le2G\|u\|/n$ and
$\|\Delta_i(u-v)\|\le4G\|u\|/n$ by (5).
Commute one difference in the first slot of
$\|\Delta_iWv\|^2$, move the second difference by adjunction,
then commute its adjoint and apply the normal equation with
$w=\Delta_i^*\Delta_i v$. This yields
$$
 \begin{aligned}
 \|\Delta_i Wv\|^2
 &\le n^{-2}\|\Delta_i v\|\|\Delta_i(u-v)\|
    +G n^{-2}\|\Delta_i v\|\|Wv\|
    +G n^{-2}\|v\|\|\Delta_i Wv\|\\
 &\le 10G^2n^{-4}\|u\|^2+
        G n^{-2}\|u\|\|\Delta_i Wv\|,\\
 \|\Delta_i Wv\|&\le 4G n^{-2}\|u\|,\qquad
 \|W\Delta_i v\|\le5G n^{-2}\|u\|,\\
 \|\Delta_j\Delta_i v\|
 &\le G\big(\|W\Delta_i v\|+n^{-1}\|\Delta_i v\|\big)
 \le7G^2n^{-2}\|u\|.
 \end{aligned}
$$
The first line is [delta_form](MagneticGrid/DifferenceForm.lean).
[RegularDifference](MagneticGrid/RegularDifference.lean) retains
the order of both steps.

For each signed path replace each increment by the corresponding
signed centered difference at $v$. A single substitution costs
at most half the bound on a second difference. Moving its value
past an earlier step costs at most twice that bound. For a path
of length $\ell$, the factor is at most $\ell/2+\ell(\ell-1)\le\ell^2$
by [TaylorWalk](MagneticGrid/TaylorWalk.lean).
The first moments of Transfer (3), the reflected path
displacement and [TaylorSum](MagneticGrid/TaylorSum.lean) give
$$
 \|Wv-\tfrac12\operatorname{discreteSlash}\,v\|
    \le7G^2 n^{-2}\mathrm{secondMoment}\,\|u\|.
$$
Take $n\ge\max(32,7000G^2,112G^2\mathrm{secondMoment})$.
Then $\|\operatorname{discreteSlash}\,v\|\le9\|u\|/(8n)$
and $\|\operatorname{laplace}_i v\|\le\|u\|/(1000n)$.
Test $v$ in (4). For $u\ne0$ the result would imply
$$
 \frac{27}{8}
 \le 2\left(\frac98\right)^2+\frac{4\cdot5000}{1000^2}
 =\frac{2041}{800}<\frac{27}{8}.
$$
Thus the test applied after the linear inverse has the lower
bound in (1) on its kernel. The three tests have combined rank
at most $2+2+4=8$. Their common kernel in the physical field
has (1) by orthogonality of the three color images. See
[WordFloor](MagneticGrid/WordFloor.lean),
[OrbitDelay](MagneticGrid/OrbitDelay.lean) and
[EightRead](MagneticGrid/EightRead.lean).

## 5. One graph on the sampled links

Let $D_F=\Gamma(F-P_-)$ for the orthogonal projection onto the
stationary graph at $U$ from [Band](MagneticGrid/BandData.lean).
Use its single $B/n^2$ comparison of $D_H$ to the transported
word at $U$, and the displayed weighted graph estimate there,
which also costs at most $B/n^2$. The patch about the perturbed
reference has chord radius $n^{-4}$.
For the link and word constants $C,D$ of
[Opposite §1](overlap_magnetic_opposite_dec28.md),
[MotionPrice](MagneticGrid/MotionPrice.lean) gives
$$
 \|D_F-W\|\le |2B+D|/n^2+DC\epsilon/n .
$$
The [zero-perturbation trial bound](MagneticGrid/WordTrials.lean)
is $\|Wu\|\le\eta\|u\|$ on each of the two sample spans, of
dimensions six and two. It uses the Taylor estimate and their
Gram bounds. In the matrix coordinates of Transfer (1) the
linear word is represented by $P_-+\Gamma W$. Only the equality
$\Gamma((P_-+\Gamma W)-P_-)=W$ is used. This matrix need not
be a projection.

Take the [original delay](MagneticGrid/GridChoice.lean), which
includes §4 and
$$
 2\eta<\epsilon/(6n),\qquad
 2|2B+D|/\epsilon\le n .
$$
Then $n(\|D_F-W\|+\eta)\le(1+DC)\epsilon\le1/1024$.
In particular (1) gives
$$
 \|D_F u\|\ge\frac1{3n}\|u\|\quad (u\in K).
$$
If a nonzero vector $w$ perpendicular to both sample spans
had $\|D_Fw\|\le\|w\|/(6n)$, take one vector $x$ from the plus
span, one $y$ from the minus span and $z$ from the line through
$w$. The three are orthogonal. For $x+y+z\in K$,
$$
 \begin{aligned}
 2\|x+y+z\|&\le 6n\|D_F(x+y+z)\|
       \le\|x\|+\|y\|+\|z\|,\\
 4\|x+y+z\|^2&\le3(\|x\|^2+\|y\|^2+\|z\|^2)
       =3\|x+y+z\|^2 .
 \end{aligned}
$$
Thus projection of the sum into $K^\perp$ is injective, requiring
$9\le8$. For a column of definite chirality, orthogonality to
the trials of that chirality suffices. This proves
[complement_both](MagneticGrid/BandFloor.lean) via
[NinthDirection](MagneticGrid/NinthDirection.lean).
On the plus and minus complements the lower bounds are therefore
$$
 \|Fu\|\ge \|u\|/(6n),\qquad
 \|(1-F)w\|\ge\|w\|/(6n),
$$
respectively. Apply both injections of [Transfer §4](overlap_magnetic_transfer_dec28.md)
to $F$ itself. The same projection enters the perturbed readings,
the determinant and the two-source coefficient. The calculation
does not require the construction of any unperturbed spectral
projection or smooth reconstruction.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
