# Independent scope review of the displacement estimate in Xu §6

**C6 ACCEPT for the conditional $SU(2)$ estimate before gradient elimination.**
I reviewed the proof independently as an AI reviewer.
The proof obtains the integral and the strict timelike vacuum remainder
from estimates on the unvaried fields and the costs of the two actions.
This decision assumes an independent source for the field estimates.
Verification under §4 remains separate.
The C6 decision in `SCORE.md` is Open.

| Reviewed input | Identifier |
|---|---|
| `Displace.lean`, entry `XuGap.Displace.Terms.displacement` | SHA-256 `0249fb2dbe7e19857c5b6ed443e64e80baf41856969ac9aa8de3afa479a2e7e2` |
| Accompanying `README.md` | SHA-256 `e8b756ac8744da3a3f7214dfbb586f7b1746787b31c1c86515a9392141f4d2a9` |
| *From Xu's compressed estimates to a gap in invariant mass* | commit `61a858571f31eff36f876d250264167745fda9b1`, formalization tree `3cbbf59cc3ff040028ec8d685872f9fd7cb4a800` |
| `SCORE.md`, line 26 and `rubric.tsv`, C6 | blobs `82fb39237ef6fe24b8c212e72727f9b1f07614b4` and `82da808023e967273f0b10f2032060d2ddfa1826` |
| Formalization `README.md`, §§2.4, 2.7–2.8, 2.10 and 4–5 | blob `c6b499380ecef598137e291f1e4aeef5f406b861` |
| Kai Xu, [*The Chiral Ring and the Mass Gap in Four-Dimensional Super Yang–Mills Theory*](https://arxiv.org/html/2612.20720v2), arXiv:2612.20720v2 | `SYM_mass_gap_reviewed.tex`, SHA-256 `8fc6803b050660df6e5c27e270f16cbc398f0145cf8c6dd6f942a8a4dfdb3b66` |

I used Xu's lines 905–955, 959–1053 and 1786–1847. C6 asks to
“Bound the displacement integral and endpoints with controlled powers
and a strict vacuum remainder.” Lines 1055 onward use the next step.

## 1. Which identity is estimated?

Write $e$ for Xu's energy, $s=\tau/e$, $r=\exp t$, $b=\log(1/e)$
and $u=re$. Fix $0<s\le S$ and $0<e\le\min(e_0,1)$ with $e_0>0$.
In `Terms` the unvaried read $B$, derivative $p$ and phased charge
$q$ are continuous complex linear maps from the primitive space into
one output space. Both spaces are complete in the assembled result.
For the operator estimate take the output in bounded operators on the
Hilbert space. For the strict estimate use vectors obtained by applying
the field to the vacuum and projecting onto timelike spectrum in the
energy band. These are separate realizations. The Banach space types
alone impose no spectral interpretation.

* `patch` and $v\ne0$ allow `CompactTransfer.divide` in `RootTest.lean`.
  It supplies $d=g_e/L_w$ on the support, with $L_w=2v\cos(k\cdot w/2)$
  and $|k\cdot w|\le1$. The offsets are at unit separation. The quotient
  is common to the samples. Its support condition alone gives neither
  a shell nor uniform bounds on a family of tests. The even estimate
  also requires $|k\cdot n|\gtrsim\tau$, a separate condition.
* `source` requires the data for **that quotient**. It gives a single
  `Circle` before the sample index, continuous bounded translates for
  each sample, `Match`, `Products.Reads` and `Costs`. The bound on the
  translates can depend on the energy and sample. The estimate uses a
  common $A\ge0$. `Match.initial` supplies (5.4), the unit equality
  from B6. `plus` and `minus` identify the two translated reads.
  `motion` and `far` fix the very $M$ and $W$ used by B7.
* `MotionLimit.lean` gives interval integrability from `exactPart`.
  Its regularization majorant can depend on the finite interval.
  `RayGradient.Realizes` matches the moving sites and lift.
  `MotionLimit.transfer` in `TransferIdentity.lean` then gives, with
  $I=\int_0^b M(t)\,dt$,
  $$
    \mathrm{offsetRead}(a_{i,e},0,g_e)-p_{i,e}(L_e z_i)
       =q_{i,e}(Z+I)+p_{i,e}Y-W_{1/e}.
  $$
  The minus sign follows by solving for the unit term. Here $L_e$ is
  the linear primitive $K+\int N$, distinct from the root multiplier.
  The proof chooses it once for all retained samples at that energy.
  The theorem promises linearity of the primitive in $z$ and allows
  the maps $p_{i,e}$ to differ.

No estimate on $N$ or on the gradient is needed. The identities in
`Match` contain no rate for the integrated error.

## 2. Where the powers enter

`RelativeMotion.lean` and `SmearedPair.lean` fix the ordered terms.
Denote $a_w$ by $c$ to distinguish it from energy. With site order
$x,y$ understood, `Products.Reads` equates $BM$ to
$(r/2)(b_{wn}\sigma-\sigma b_{wn}+ca+ac)$ at $(r,u)$
and $W$ to $a\sigma+\sigma a$ at $(1/e,1)$. There is no lone $r b_{wn}$.
These are two equalities of sums. Identifying the six functions as
actual ordered products on the same divided test is an application
hypothesis. The structure does not enforce that interpretation.

For the four even terms the field powers from (6.3) give
$r^3 r^2=(r^2\sqrt r)^2=r^5$. Thus `Products.rescale` yields
$r^4\|BM\|=\|\mathrm{scaled}\|/2$. `Products.Even` supplies
$(A/2)u^3\sqrt s$ for **each** scaled term. Summing four terms
and multiplying by one half gives $A u^3\sqrt s$. Each odd term
has factor $r^{9/2}$ and `Products.Odd` supplies $(A/2)u^{5/2}s^{3/2}$.
These hypotheses range over $r\ge1$, $0<u\le1$ with one constant.
The endpoint uses only $u=1$. Hence
$$
  \|BM(t)\|\le A e^3\sqrt s\,\exp(-t),\qquad
  \|W_{1/e}\|\le A e^{9/2}s^{3/2}.
$$

The product bounds are C4 inputs in rescaled units. They require
the offset-preserving weights $2+0$ and $1/2+3/2$ for the even terms,
$3/2+0$ for the odd terms, and an admissible even transfer patch.
`CompactProduct.lean`, blob `e1a13174343052c74a666dc95d3ef294f3a5472b`,
provides C2's polynomial control and compact limit under its hypotheses.
It supplies no such shell powers by itself. No intermediate projection
is used here.

I tested for circularity by reversing the construction. For arbitrary
numerical reads write $m=BM(\log r)$ at $e=u/r$. Assign the four
unscaled entries $(1,-1,1,1)m/(2r)$. Their sum with the indicated
signs and prefactor is $m$. Each scaled norm is $r^4\|m\|/2$.
Assigning $W/2$ to each odd entry at $u=1$ works similarly. Set
unused entries to zero. Thus the **existence** of abstract entries
satisfying the coarse bounds and matches can merely repackage the
coarse point and endpoint estimates. This reverse construction
would give no independent derivation. With the actual ordered words
as inputs, C4 supplies their bounds separately. The proof uses the
forward implication and I find no circular use of the integral or
strict remainder.

## 3. Single fields, actions and integration

`Costs.evenZ` is the weight-two C4 bound $Ae^3\sqrt s$ at unit
separation. `oddY` is $Ae^{5/2}s^{3/2}$ **before** differentiation.
For a fixed `DottedSpin.High` decomposition, `high_uniform` sums
the component constants in `SpinBounds`. The extra $e^k$ vanishes for
$k>0$, so `high_strict` needs a strict input only at spin $3/2$.
The identification of this read with $BY$ remains required.

`chargeZ` and `chargeM` cost $A\sqrt e$ at $Z$ and each $M(t)$.
`operator_charge` and `vacuum_charge` recover $4\sqrt e$ and
$2\sqrt e$ for one frame component from `ChargeBounds.lean` given
the respective charge movement identities. The phase has norm one.
The vacuum identity needs annihilation and preservation of timelike
support. `diffY` costs $Aes$. `derivative_patch` in conjunction with
`TransferPatch.lean` gives this cost given the translated block bound,
the convolution identity and uniform kernel norm. These lemmas justify
the form of the required estimates. `displacement` takes `Costs` as
input and does not instantiate those identities.

`Inputs.read_le` moves each continuous linear read through the Bochner
integral before applying the triangle inequality. The integral of
$\exp(-t)$ over $t>0$ is one. Thus $\|BI\|\le Ae^3\sqrt s$ and
$\|qI\|,\|qZ\|\le A^2e^{7/2}\sqrt s$ separately. The derivative costs
$A^2e^{7/2}s^{5/2}$. `Inputs.powers` gives
$$
  \|q(Z+I)+pY-W\|
  \le (2A^2+A^2s^2+Aes)e^{7/2}\sqrt s .
$$
At $e=1$ the integral is zero. For $s$ approaching zero the coefficient
is bounded by $2A^2+A^2S^2+AS$ whenever the inputs share $A$ and
the threshold. `shells` makes that order of quantification explicit.
The assembled theorem fixes $s$ and does not produce common input
constants from separate choices for each $s$.

## 4. Strict limit and attempts to falsify it

Fix a sample and $s>0$. For each fixed $r$, `Products.Vacuum`
requires the four scaled even reads to be $o(u^3)$ as $u\downarrow0$.
`Products.Vacuum.strict` composes with $u=re$ and obtains `StrictM`.
For every fixed $t>0$ the interval eventually includes $t$. The
normalized density
$$
  {\bf1}_{(0,b]}(t)\,\|B M(t)\|/e^3
$$
therefore tends to zero. It is measurable up to null sets and bounded
by $A\sqrt s\,\exp(-t)$ on the fixed positive half-line.
`StrictM.mass_zero` applies dominated convergence along the whole
right filter. This proves $\|BI\|=o(e^3)$ and controls the **integral
of norms** needed for $qI$. It avoids estimating $qI$ by $\|BI\|$,
which the pointwise charge premise alone would not justify.

The remaining strict inputs are $BZ=o(e^3)$ and $BY=o(e^{5/2})$.
After division by $e^{7/2}$ the far term costs at most $Aes^{3/2}$.
`Strict.remainder` therefore gives $o(e^{7/2})$ without a moving-radius
C5 assumption. The same $L_e$ works for the coarse and strict conclusions
on the given family. The adjoint requires its own matching data.

Two scalar checks isolate the quantifiers. At $A=2$, $s=1$, choose
the four scaled entries in order as $(1,-1,1,1)u^3$. The normalized
mass is $2(1-e)$, so the uniform bound alone cannot give strictness.
Multiplying the entries by $u$ makes the mass $2e\log(1/e)$, which
vanishes even though the scaled entries at the far endpoint stay
unchanged. Conversely, a unit density on $(b-1,b]$ for $b>1$ tends
pointwise to zero with integral one. The common integrable bound
excludes this escape. These checks concern the estimate alone.

## 5. Limits of the decision

Termwise bounds imply the estimates for the sums. Cancellations
prevent the converse. The combined form of (6.4) and its strict version
can instead enter through `Boost` and `StrictM`, using `divided`
and `Strict.tested` with a consistent choice of family. The product
entry point has stronger premises. Neither route derives (6.3), C4
or C5. A physical application must realize the same shell, fields,
spectral reads, charges, tests and constants throughout. The directional
derivatives must agree with the physical momentum multipliers for C7
to remove the gradient.
There is no uniform little-o assertion over varying $s$ or samples,
no conclusion on the null cone and no composed mass-gap result.

I matched all 27 public declarations to their axiom reports for the
specified source. Only `propext`, `Classical.choice` and `Quot.sound`
were reported. The successful single-file Lean 4.19.0 record uses
commit `6014833c8c867d2ed4291d3f3c4c06a9a8e8d0c1`.
At the reviewed commit the existing proof modules are unchanged and
`XuGap.lean` adds `XuGap.CompactProduct`. My check against this
larger import set is static. A clean replay and conformance to the
module and declaration checks in `verify.py` remain outstanding.

Signed by GPT-6.3 Astra AI reviewer operated by Shaoyang Guo, 27 December 2026 UTC.
