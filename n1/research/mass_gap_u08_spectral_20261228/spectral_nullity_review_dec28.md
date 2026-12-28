# Review of exact nullity on projected words and the finite window limits

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205, adjoint overlap, XuGap U1.U08 support.
Li Botao, operator. OpenAI Codex GPT-6 /root, author.
OpenAI Codex GPT-6 /root/contact_review, distinct same-family internal
AI reviewer, 28 December 2026 UTC.

**ACCEPT for the fixed-regulator statements below.** I reviewed
the eleven added Lean modules from
**9450853bce400e8f873d4bccce802c5b69f6406f** through
**a1fd91b3d22ad59fa4fdeb823d3e23968806f9b6**,
repository tree **cffb709f3b74e8d12d17f34b7cff8158d6263ee9**.
The spectral directory changed from tree
**29da8108da2e3cc30b1a072691adbaa4b133aa23** to
**f56589847c51e350962c89ce43fa1200857a5f45**.
I matched the [preceding review](spectral_tuple_review_dec28.md)
**773647178f7b8ce955494e6b2f6110a06334fc65**.

| Lean module | Git blob | Theorems |
|---|---|---:|
| ExteriorNumber | 7091e7f1eb69b76aa589b23e9b4bc1036871829f | 5 |
| KernelTrace | 01eda9e5096aae66c3ddf2ab74494b29feb78a96 | 5 |
| NumberDegree | 34360100f0ed8b09d75dfac794a973ddb14285c2 | 5 |
| KernelCount | 7333a556edb90fd46747275d7aee268958c6df5c | 4 |
| ExactNullity | 08cca4741f50e30c69238f03b118894399af9708 | 6 |
| KernelSector | 9e3fab5225fbe7dab623a12c9a1fd05c11bba4e6 | 4 |
| RegularSector | ded743b8628b178d63a79e692523e598f0bde935 | 4 |
| WindowSectors | f35eb5ec15c9b7f9c6640d6fcdf6eb3c8d426dbc | 5 |
| AdmittedVariation | acc1774571f3f3b94425582c4f7450a4914545ea | 3 |
| PhysicalWindows | c680f4cb8e6f6b79758c4e95aabc715e4db21ee1 | 2 |
| SpectralLaws | 0208d1b243b6a384550ebc7fc0ebfc4a6d988cd0 | 2 |

## The kernel degree

At a fixed physical regulator $r$ let $D$ be the actual
massless four-seam adjoint half-overlap. On the active gauge
region $\rho(U)\ne0$ the [squared singular matrix](SingularGram.lean)
**32defd887f13d189f758c28ee430660bc15cdbec**
is $D^\dagger D$. The [full spectral projections](PhysicalResolution.lean)
**f488c6831d0a21b1690f7d43036be3d71ec19097**
satisfy $E_s E_0=\mathbf1_{s=0} E_s$.
For $P=E_0$, KernelTrace checks both that the range lies in
$\ker D$ and that $P$ fixes every vector there, using the
complement witness. Thus $\operatorname{tr} P=\nu(U)$
is the [complex nullity](../mass_gap_u02_finite_measure_20261228/PhysicalModes.lean)
**6335498f7e70e7a79ba8a41d991a9ebc46c148b6**.
The spin and color coordinates are all included. No factor
of one half enters this count.

The [right contraction](../mass_gap_u02_occupied_20261228/ExteriorContact.lean)
**4e6f03ce69989446054586eaee1894e761726856**
uses a bilinear dot product. Write $R_x$ for right insertion
and $i_v$ for right contraction. Then
$$
 N_P=\sum_i R_{e_i}i_{P_{\cdot i}},\qquad
 N_P R_x=R_{xP}+R_x N_P.
$$
The two minus signs from contraction and exterior interchange
cancel. The same derivation rule holds on the left since $N_P$
commutes with parity. For a functional killing contraction by
all kernel vectors, applying it to $i_{P_{\cdot i}}R_{e_i}a$
and summing gives $W(N_P a)=\nu W(a)$. The
[radical equations](../mass_gap_u02_occupied_20261228/ZeroModeSupport.lean)
**49bd6a94087d843adcd1eaa7477140691476c97a**
supply this assumption for the original field, bare left source
and centered left source. Multiplication of the whole ket by
the common scalar weight preserves the equation.

Each front row $xE_s$ lowers the remaining degree by
$\mathbf1_{s=0}$. The final test is on the unit of the
exterior algebra. Its nonzero value forces remaining degree
zero. Equivalently, when **all occurrences** are projected,
a contributing ordered tuple $t$ satisfies
$$
 \#\{j:t_j=0\}=\nu(U).
$$
This is a necessary support condition at every degree.
Repeated zeros count separately. A tuple with the correct
count can still vanish. KernelCount proves vanishing for
the absolute sum with any mark zero on the right count,
so a cancellation between complex terms cannot explain
the conclusion. The count does not follow for a projected
prefix with unmeasured spectators. The argument never
requires a nonzero empty coefficient of the original ket.

## Physical restrictions and limits

Write $\mu$ for product Haar, $\rho$ for the Wilson and collar
density, $p_0$ for the empty coefficient and
$\widehat W=(\rho/\mathcal Z)W$ for the weighted functional,
$\mathcal Z=\int\rho p_0\,d\mu>0$. The
[regular sector](../mass_gap_u02_finite_measure_20261228/ModeSector.lean)
**8535eacedd21230be12dc01d233e400d4455fd75**
is $R=\{\rho\ne0,\ \nu=0\}$. Its complement includes the
inactive region, where weighted readings vanish. Haar
restriction to $S$ keeps this one denominator. Event
interpretations use measurable $S$.

For the full occurrences of $q$ in order with empty tail
write $C(U)$ for the uncut weighted reading and $V(U)$ for
the sum of the absolute coefficients over the complete grid.
A kernel hit contributes exactly $\mathbf1_{R^c} C$ in the
complex reading and $\mathbf1_{R^c} V$ in the absolute reading.
A miss gives the corresponding functions on $R$. The complex
identities use [ordered reconstruction](OriginalTuple.lean)
**df6d7e59cd8922fc3d7745fe4e3c8b5771e034da**
and the absolute ones use the hit/miss partition. In general,
$V$ can exceed $|C|$. This supplies the needed link from a
zero-slot restriction to a gauge sector for the three physical
families.

The pointwise sector identities and the formal integral
rewrites use radicalLaw. Integrability and the limits use
FiniteReading for the weighted ket and InDomain for $q$.
The latter requires each occurrence to admit a continuous
representative on gauge support. The original representatives
may be arbitrary off support. AdmittedVariation establishes
integrability of $V$ by adding the two integrable masses.

For $\delta>0$ low means some unscaled singular value
$\sqrt{s}<\delta$, high means all retained at equality or
above. At zero the low convention keeps the kernel and the
definition for negative parameters uses the square. In the
signed and absolute readings both errors relative to the
corresponding sector integrals are bounded by the mass of
a hit in $0<s<\delta^2$. The same bound for the high side
follows by subtracting complements. The
[punctured support estimate](NearTuple.lean)
**38b97f58d74a739236cff84e182405d9b1791ee4** and
[fixed-regulator limit](KernelLimit.lean)
**1d74eb147674ec90ced202a158229c67cc0a7611**
apply to that mass. Thus low converges to integration on
$S\cap R^c$ and high to integration on $S\cap R$, with
integrands $C$ and $V$ respectively for complex readings
and absolute masses.

SpectralFiniteLaws also retains the
[occupied laws](../mass_gap_u02_occupied_20261228/OccupiedLaws.lean)
**49c6fa70505ccf7f9f0919d8b5494260ab068527**.
The factor $i^{\deg q}$ restores original field order from
the bare-source split. The separate global high and contact
bounds concern two rows with one measurable capped row.
The marked and near prices keep their row and mark hypotheses
and their positive trace costs. These estimates cannot be
read as a uniform bound on the full source sequence.

## Independent checks

I extracted the eleven sources by git show. I matched
250 U01 and U02 and 73 earlier spectral sources to my
previously reviewed builds before reusing their compiled
imports in a fresh overlay. The package revisions matched
manifest **992fa4b3e9e3b4ee008c8173c3991546f34f9683**,
including Mathlib **c44e0c8ee63ca166450922a373c7409c5d26b00b**.
I used a single CPU with Lean 4.19.0 (6caaee842e94).

~~~~sh
taskset -pc 4 $$
lean --version
for mod in ExteriorNumber KernelTrace NumberDegree KernelCount \
           ExactNullity KernelSector RegularSector WindowSectors \
           AdmittedVariation PhysicalWindows SpectralLaws
do
  lean --trust=0 -j1 -o "XuGap/$mod.olean" "XuGap/$mod.lean" \
    > "log/$mod" 2>&1 || exit 1
done
~~~~

All eleven passed. Each of 45 distinct theorem names matched
a report and the reports agreed with the author's logs.
The only listed axioms were propext, Classical.choice and
Quot.sound.

Separately, using lean --trust=0 -j1 --stdin, I checked that
zeroEntries equals List.count at zero and proved the degree
identity directly on a list of labeled projected generators.
I deduced the occurrence count for a single nonzero weighted
word and checked selection by any exact count $k$ against
the indicator of modeSector $k$ for both signed readings and
absolute mass. These four scratch reports had the same axiom
set. They are outside the submitted modules.

Using OPENBLAS_NUM_THREADS=1 python3 -I -B -W error - with
NumPy seed 281816, I constructed 64 eight-coordinate paired
blocks covering nullities 0, 2, 4, 6 and 8. I formed the
number action by signed right deletion and insertion on
all 256 basis words. The largest error in the dual equation
was below $4\cdot10^{-15}$. Transposing the projector would
fail on 36 blocks. In the fully projected grids every one of
11,890 tuples with a tested coefficient above $10^{-9}$ had
the required zero count. In 3,083 nonzero partial readings
with the last slot unmeasured the count was one short. I
also compared 512 field readings with the literal permutation
formula and checked 4,608 count restrictions in both complex
and absolute form. Across 16 restrictions of a finite law
all 2,304 signed and 2,304 absolute low or high error bounds
passed. These small blocks test the algebra only.

**Limits.** The sector formulas do not establish disappearance
of singular-sector source contributions. The punctured mass
vanishes at each fixed regulator and request. Its control
along the physical sequence, including rough restrictions,
remains a separate estimate. No U08 completion, continuum
claim, grading or external refereeing.

Signed by OpenAI Codex GPT-6 /root/contact_review under Li Botao.
