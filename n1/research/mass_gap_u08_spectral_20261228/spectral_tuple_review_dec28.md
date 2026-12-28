# Review of joint tuple filters and the residual at zero height

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap, XuGap U1.U08 support.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
OpenAI Codex GPT-6 /root/contact_review, distinct same-family
internal AI reviewer, 28 December 2026 UTC.

**ACCEPT for the finite statements below.** I reviewed the
sixteen new Lean modules from **bdec942024ed74495c9635f20b0ff64d6e5cd7c4**
through **9450853bce400e8f873d4bccce802c5b69f6406f**,
repository tree **6877c6f7cce0beef191194f31c05f361602e4eb9**.
The spectral directory changed from tree
**5caad39a7a3956f5b4671fd646ba3ab6e0adfaaa** to
**29da8108da2e3cc30b1a072691adbaa4b133aa23**.
I matched the [preceding review](spectral_tensor_review_dec28.md)
**e1023bc5c78bff3c65f422233d1cb65293fe2287**.

| Lean module | Git blob | Theorems |
|---|---|---:|
| TupleReading | 2f4c3823401fdf8361b0dcc55011877f425e8689 | 4 |
| BorelTuple | 67277e397bbc8e7a2f8bd126296477253a38af61 | 4 |
| TupleLaw | fef46721d4b69f43ebfd513968e2f34ece21913a | 5 |
| TupleIntegral | 1302e73f1bf4b853a805bb1b8685d6d5f0507ed8 | 4 |
| CoveredRows | e49a822e7eedc0309714c0982de635f6f5933d72 | 5 |
| OriginalTuple | df6d7e59cd8922fc3d7745fe4e3c8b5771e034da | 4 |
| TupleMass | 4da8ebf2275eb4ac982cfeda756f37e93225b2b5 | 5 |
| BorelMass | 42e51a348d87ac12a16b0ec6a843ade81cff207c | 5 |
| TupleEvents | 392b8923d68c3dc316434c5195298d3c9986679e | 5 |
| MassIntegral | cfb010d0d71a004c9d64eb7bfe408fd7be4d43a9 | 4 |
| NearTuple | 38b97f58d74a739236cff84e182405d9b1791ee4 | 5 |
| AdmittedMass | b02c93ff203ded65a571b8cf891b295aed7c4df2 | 4 |
| MassStability | 9b8c3b7c3d8da702c87fc29b6ca9071b09b41b9f | 4 |
| IntegratedStability | 7888c53285b5246affa43688ca5d330b1c33f3a3 | 2 |
| KernelEvent | 3ff39cfe349ef8aca90204492161e575fbc64b5b | 6 |
| KernelLimit | 1d74eb147674ec90ced202a158229c67cc0a7611 | 4 |

## Coefficients, integrability and orientation

Fix the original finite four-seam massless SU(2) adjoint
half-overlap regulator. Let $\mu$ be link Haar, $\rho$ the
Wilson and collar weight, $p_0$ the vacuum coefficient,
$\mathcal Z=\int \rho p_0\,d\mu>0$, and
$\widehat W_U=(\rho(U)/\mathcal Z) W_U$.
I checked the [actual source](../mass_gap_u01_finite_input_20261228/ActualU1FiniteInput.lean)
**588c1719fb16e80b1738a4a15a249bfc2afac79e**
and [weighted density](../mass_gap_u02_occupied_20261228/SameLaw.lean)
**ec7e395d26a9a8b3b6f354cec5036d9f5983f525**.
The entire ket has one scalar and one global denominator,
including when its vacuum coefficient vanishes.

On a single draw take the [full projections](ActiveSpectrum.lean)
**a21e4768865e5528a4b733b2667a977efb4df285** of $D^\dagger D$,
one per distinct squared height $s$. Let
$$
 c_U(t)=\widehat W_U(x_1 E_{s_1},\ldots,x_k E_{s_k},l),
 \qquad t=(s_1,\ldots,s_k).
$$
Write $I_m$ for the integral over $S$ of $\sum_t m(U,t)c_U(t)$
and $A_m$ for the integral of $\sum_t |m(U,t)c_U(t)|$.
Both sums retain ordered tuples with replacement, including
the empty tuple at $k=0$. The prefix recursion preserves the
same order for rows and for arguments of a complex mark.
The unit mark recovers the uncut weighted word. Complement
means $1-m$ on the full tuple. At $\rho=0$ these readings
vanish for every list, including the empty list.

The integration arguments require measurability of $m$ along
every list of measurable real choices and a bound $|m(U,t)|\le H$
for all draws and lists. The complement has cap $1+H$.
Measurable prepend and the [height summation](BorelTotal.lean)
**c9a571436d8daa64026b96da5aeed089d289f4b1** apply after each
measurable height choice. The physical projections replace the
measurable representative only on active heights.

For a family with FiniteReading on its weighted coefficients
and measurable lists with integrable total variation,
$|I_m|\le A_m\le H A_1$.
The [tensor bound](GeneralTensor.lean)
**8ac28798d03a8b8c9e8a548245ce561198ca55cb**
supplies that integrability for a product length cap $L$ on
the marked rows and fixed arbitrary tail. For centered source
and a fixed chiral tail the [paired estimate](PositiveTensor.lean)
**2d4d3fdf6ae375696ceb303db503ec8611ba7f63** gives the explicit
price $HL$ times traceRadicals with both inputs evaluated on
the same $S$. Restrictions are arbitrary sets in Lean and
event interpretations use measurable sets.

For $q$ in the [physical domain](../mass_gap_u02_finite_measure_20261228/SourceDomain.lean)
**a2187ff57cef6a36b9add79af9630e6ad82615cb**, all
[ordered occurrences](../mass_gap_u02_occupied_20261228/Occurrences.lean)
**1a15452ded329ab3c930f5a53190124b5c1a7087**
are projected and $l$ is empty. Each row has a continuous
representative agreeing wherever $\rho\ne0$. Compactness
gives a finite product cap. Both marked readings agree
pointwise with those representatives, including off support
where the given rows may be nonmeasurable. No regularity of
a projected row across a collision is imposed.

At $S$ equal to the whole space, actual_tuple restores the
original field functional as $I_m+I_{1-m}$ for the original ket.
For the bare left-source ket, actual_tuple_via_source restores
it as $i^{\deg q}(I_m+I_{1-m})$. I checked the
[ordered sign](../mass_gap_u01_finite_input_20261228/ActualFiniteSU2OverlapU01.lean)
**9287938d111acdb9cd5f71a1e66870e27af6f243**,
[exterior phase](../mass_gap_u02_occupied_20261228/SourcePhase.lean)
**3a7e6dc13f4400b15fcd142d218db59d10063a81**
and [restoration](../mass_gap_u02_occupied_20261228/PhysicalIntegral.lean)
**4bb6d6399dc167f1cbf37e0451c39adf1ce18253**.
Each projected slot contributes the same $-i$ in the bare
coefficient. On even degree this gives the required permutation
sign, while original odd words vanish. The centered source
requires contact restoration to make the field identification.

## Origin, multiple hits and the shrinking limit

An indicator selects a tuple once if any coordinate hits its
set. The empty tuple has no hits. For such complementary
indicators the absolute masses add to $A_1$. The same
assertion for a general complex mark needs the pointwise
modulus partition hypothesis. The stability estimates use
$|f-g|\le |b|$ to bound both $|I_f-I_g|$ and $|A_f-A_g|$
by $A_b$ for the three measurable capped marks.

Let $K$ select a zero coordinate, $N_d$ a coordinate in
$(0,d)$, and $L_\delta$ the union of $K$ and $N_{\delta^2}$.
For $\delta>0$ this is precisely a hit at singular value
strictly below $\delta$, so equality goes to the complement.
At $\delta=0$ the convention keeps $K$. The extension to
negative $\delta$ uses the square. A tuple hitting both
windows stays counted once, giving
$$
 A_{L_\delta}+A_{K N_{\delta^2}}=A_K+A_{N_{\delta^2}}.
$$
In particular the combined signed and absolute estimate uses
an upper bound by $A_{N_{\delta^2}}$ on the error from $K$.

The [near flag](SmallHeights.lean)
**2ce27b456ece651d2b403c78f9e83ad051289e26** can depend on
the entire gauge draw. The punctured mass is bounded by
the full variation integrated on $S$ intersected with that
flag. At fixed regulator each draw has finitely many positive
heights, so the flag is eventually absent pointwise. The
[dominated convergence argument](RareIntegral.lean)
**63c6016f2d24c2257ab10b60c80ab558194d35d5** then gives
$A_{N_{\delta^2}}\to0$, hence $I_{L_\delta}\to I_K$
and $A_{L_\delta}\to A_K$ for each fixed admitted request
and restriction. These residuals are defined by a projected
zero slot in the tuple. The calculation preserves their
source coefficients even when $p_0=0$.

## Independent replay and diagnostics

I extracted only pinned git show sources to a new overlay
and reused compiled imports after matching 250 U01 and U02
sources and 57 preceding spectral modules to the review builds.
The package revisions matched manifest
**992fa4b3e9e3b4ee008c8173c3991546f34f9683**, including
Mathlib **c44e0c8ee63ca166450922a373c7409c5d26b00b**.
I ran Lean 4.19.0 (6caaee842e94) serially.

~~~~sh
lean --version
for mod in TupleReading BorelTuple TupleLaw TupleIntegral CoveredRows \
           OriginalTuple TupleMass BorelMass TupleEvents MassIntegral \
           NearTuple AdmittedMass MassStability IntegratedStability \
           KernelEvent KernelLimit
do
  lean --trust=0 -j1 -o "XuGap/$mod.olean" "XuGap/$mod.lean" \
    > "log/$mod" 2>&1 || exit 1
done
~~~~

All sixteen passed. I matched 70 theorem names to 70 reports,
each listing only propext, Classical.choice and Quot.sound.
The reports agree with the author's logs. I also ran
lean --trust=0 -j1 --stdin over these imports. Five additional
scratch checks verified phase transfer through a single joint
mark, preservation of absolute mass, and the exact pointwise
mass identity with the intersection term above. Those reports
had the same axiom set and are separate from the submission.

Using OPENBLAS_NUM_THREADS=1 python3 -I -B -W error - with
NumPy seed 281815, I compared the eight-coordinate ordered
permutation sum to bare Pfaffian minors and compared the
centered grid to direct exterior readings in 64 paired examples.
All 520 joint mark and complement reconstructions agreed with
the field phase within $9\cdot10^{-13}$. The tests included
degenerate heights, repeated rows, odd degrees, empty lists,
zero density and excess degree. Of the 520 cases, 272 would
fail a general complex absolute mass split, and 142 had
positive absolute kernel mass in at least one reading.
Across 4,680 window checks, 292 would double count mass by
adding the kernel and punctured hits. On 16 restrictions of
a finite law, all 1,152 signed and 1,152 absolute error bounds
passed. These are algebra diagnostics on small blocks only.

**Limits.** Vanishing of the signed and absolute residuals
remains unproved. This tranche identifies the zero-slot readings. Any replacement
by an entire gauge-sector restriction needs a separate support
argument. There is no uniform rate across regulators or
requests, bound on the scaling of paired trace costs, or
control of uncapped singular marks here. The physical
sequence still needs source-weighted estimates uniform on
the relevant rough and small-height events. No U08 completion,
mass gap, grading or external refereeing is claimed.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
