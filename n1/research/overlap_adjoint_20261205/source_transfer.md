# Exact November comparison suppliers for the adjoint overlap route

Author: ChatGPT GPT-6 Astra Pro, `/root/overlap_sources`, 5 December 2026.
Human operator: Li Botao. Scope: source audit and explicit conditional
mathematical implications. This is not a new proof of an interacting continuum
limit, a Lean build, a Majorana reflection-positivity theorem, or a score award.
The parent packet supplies the repository input commit and live task record.

All November proof references below use
[`OpenAI-chiral-20261115@986dd35e0c0c930b90b0cd5886fb066ff7126be0`](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0).
The retrieved Git blob hashes are in `source_transfer_manifest.json`.
This audit starts after the prior
[`adjoint_full_operator_audit.md`](../november_majorana_transfer_20261201/adjoint_full_operator_audit.md):
its admissibility, negative-mass kernel gap, complete overlap Ginsparg-Wilson
identity, reality and locality calculations are prior work, not new credit.

## 1. What the final positivity transfer actually requires

The source distinguishes the original density from an auxiliary heat density.
It compares their *normalized full Fock-space densities*, not merely their
vacuum determinants or their kinetic operators. The denominator remains the
original unsquared complex partition function throughout this comparison.

The following names and normalizations are the donor's. In `Divide.lean`,
`W` and `W'` are the original and auxiliary offset-compensated vector densities;
`A` and `At` are their vacuum integrals. `vZ` and `vY` are the corresponding
normalized vector densities. `nK` is the number of gauge sites. The scalar
letters `a,b,c,d',epsilon` are that file's bounds.

The original `Priced` input includes

\[
 |A|\ge e^{-a\,\texttt{nK}},\qquad
 \|\texttt{vZ}(i)\|\le e^{b\,\texttt{nK}}.
\]

The auxiliary `Priced` input includes

\[
 |\texttt{At}|\ge e^{-c\,\texttt{nK}}.
\]

Measurability and integrability are separate hypotheses. If

\[
 \sup_i\|\texttt{W}(i)-\texttt{W'}(i)\|\le\epsilon,
\]

the unit vacuum functional on the probability reference measure gives

\[
 |A-\texttt{At}|
 \le\int\|\texttt{W}(i)-\texttt{W'}(i)\|\,d\mu(i)
 \le\epsilon.
\]

Both normalization identities then give the exact subtraction

\[
\begin{aligned}
\texttt{At}\bigl(\texttt{vZ}(i)-\texttt{vY}(i)\bigr)
&=\texttt{W}(i)-\texttt{W'}(i)
 +(\texttt{At}-A)\texttt{vZ}(i),\\
e^{-c\,\texttt{nK}}
 \|\texttt{vZ}(i)-\texttt{vY}(i)\|
&\le\epsilon+\epsilon e^{b\,\texttt{nK}},\\
\|\texttt{vZ}(i)-\texttt{vY}(i)\|
&\le(1+e^{b\,\texttt{nK}})\epsilon e^{c\,\texttt{nK}}.
\end{aligned}
\]

This is
[`Divide.strip_difference`, lines 77–90](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/LocalLimit/Transfer/Divide.lean#L77-L90).
The lower-bound transport in the same file needs the stronger quantitative
condition

\[
 \epsilon\le\tfrac12 e^{-a\,\texttt{nK}}.
\]

It then proves `At` has the lower bound with exponent `a+1`. Finite
nonvanishing by compactness is not an input with the stated volume rate.

For an operator-valued source `F` with `sup ||F|| <= w`, integration yields

\[
 |\texttt{ratio}_{\mathrm{actual}}(F)
       -\texttt{ratio}_{\mathrm{heat}}(F)|
 \le w\,\texttt{divisionBill}.
\]

This is
[`Bridge.Gap.mark_bound`, lines 144–153](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/LocalLimit/Transfer/Bridge.lean#L144-L153).
It retains source-saturated components of the density; a vacuum-only estimate
cannot replace its vector norm.

## 2. The required rates and the exact order of quantifiers

The source's actual-to-heat comparison at observing scale `i` is

\[
\begin{aligned}
\texttt{outage}(T,i,n,m)
={}&\texttt{horizontalPrice}(T,i)
 e^{-(\log2)n^4}
 e^{(\texttt{volumePrice}(T,i)+1)m^4},\\
\texttt{divisionBill}(T,C,\tau,i,n,m)
={}&\left(1+
 e^{(\texttt{expense}(C,R,x,\tau,i)+|\texttt{serviceCost}(T,i)|)
        \texttt{sites}(\texttt{cell}(m,B,R.L,i))}\right)\\
&\quad\cdot\texttt{outage}(T,i,n,m)
 e^{(\texttt{expense}(C,R,x,\tau,i)+1)
        \texttt{sites}(\texttt{cell}(m,B,R.L,i))}.
\end{aligned}
\]

Here `buoy n = n^4`, `trunk b n = n^4+n+1+b`, and `m` is the
period parameter. These are donor scale labels, not a physical gluino mass.
The observing-scale site count is exactly

\[
 \texttt{sites}(\texttt{cell}(m,B,R.L,i))
 =(4B(R.L)^i)^4m^4.
\]

The relevant statements are
[`Horizontal.horizontal`, lines 165–182](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/LocalLimit/Transfer/Horizontal.lean#L165-L182),
[`Bridge`, lines 64–112](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/LocalLimit/Transfer/Bridge.lean#L64-L112),
and [`Cone`, lines 39,72–99](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/LocalLimit/Transfer/Cone.lean#L39-L99).

The exponential UV gain pays the extensive volume losses on the cone

\[
 m^5\le n^4+n+1+b.
\]

For fixed observing scale and fixed constants, the donor proves that its
comparison bound tends to zero uniformly on this cone. This does not prove
the underlying price and history hypotheses for a new regulator.

In particular,
[`Voyage.Tape`, lines 61–76](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/LocalLimit/Voyage.lean#L61-L76)
retains an individual `kick` for each period, an original compensated
partition lower bound, actual `FromShot` histories, and a compatible auxiliary
`Donor`. `Course.thaw` at lines 148–155 quantifies uniformly over periods
*after that period's kick is met*. The histories share a cutoff schedule and
reference pivot. Their bare coupling and other parameters need not be equal
between periods. `Outpost.daybreak`, lines 36–50, uses selected common
subsequences and does not assert uniqueness of all subsequential limits.

### Transfer obligations for the present route

| Required datum | Supplied by bare overlap locality or Pfaffian positivity? |
|---|---|
| Full original and heat densities with every generated interaction and every Majorana source coefficient | No |
| Same actual RG step, source transport and counterterms for both histories below their matching scale | No |
| Original unsquared vacuum lower bound with the specified per-volume exponent | No |
| Full-density upper bound and UV-decaying difference with the displayed volume costs | No |
| Period-dependent admission thresholds and a common cutoff schedule | No |
| Identification of the allowed limiting observables with the physical graded hierarchy | No |

The generic norm subtraction is reusable. The source's `Service`, `Parcel`,
`Donor`, Fock density and `SU.group` types still refer to its SU(5) theory.
Changing the representation in the Wilson-kernel gap theorem does not create
these coupled gauge-fermion objects.

## 3. Positive density is not the donor's reflection-positive input

[`Smokestack.Metered`, lines 22–31](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/SU5/FiniteGaugeData/Marked/Journey/Smokestack.lean#L22-L31)
requires normalization, linearity, a full-volume density bound, the geometric
`Roof` and `LoomLaw`, and nonnegative reflected forms for even observables in
a buffered band. Its iteration additionally proves reflection compatibility
and separated-product submultiplicativity of `cash`.

For support width `d`, it obtains the exact local estimate

\[
 |Xf|\le
 \exp\!\left(D[2(d+\texttt{addgap}(K))]^4\right)
 \texttt{cash}(L,f).
\]

The detailed proof is `homestead`, lines 133–160. Here `D` is the source's
nonnegative density-cost constant, not the overlap Dirac operator.
Both even parity and the buffer belong to this theorem's hypotheses.
The source's later treatment of other grades is a separate dependency;
this audit does not replace it by even-only positivity.

The positive-type gauge cutoff proposed in the parent packet can supply a
pure-gauge reflected-form statement. Multiplying it by a nonnegative
gauge-dependent overlap Pfaffian does not by itself preserve that statement.
The fermion reflection operation, odd observables, and actual-to-positive
comparison still require their own proof on the coupled measure.

## 4. The residual Z4 question is not settled by the donor index data

[`Phase.Global.orbit`, lines 90–95](https://github.com/yang-mills-group/OpenAI-chiral-20261115/blob/986dd35e0c0c930b90b0cd5886fb066ff7126be0/YM/CF/Phase/Global.lean#L90-L95)
constructs the specified SU(5) determinant-line section. Its conclusion is
not a representation-uniform theorem that the adjoint SU(2) overlap index
is divisible by four. The prior packet correctly distinguishes the even
index implied by the quaternionic real structure from divisibility by four.

There is a precise sufficient route: on every component of the admitted
finite-lattice configuration space, construct a path of invertible Hermitian
Wilson kernels to a representative whose adjoint index is proved to be
`4Q`. The trace of the sign function is continuous along that path and
integer valued, so the endpoint equality propagates through the component.
For a path parameter `t`, this is the elementary implication

\[
 H(t)^2\ge\tfrac12 I\quad\Longrightarrow\quad
 t\longmapsto-\tfrac12\operatorname{Tr}\operatorname{sign}H(t)
 \text{ is continuous and integer valued, hence constant}.
\]

The missing statement is that *every* component of the actual admitted set
has a suitable representative or an index-preserving refinement. No such
component theorem was located in the audited November sources.

Adams, [hep-lat/0001014, sections I–II](https://arxiv.org/pdf/hep-lat/0001014),
distinguishes fermionic and geometric lattice charge and proves a classical
continuum-limit result. That statement has a fixed smooth continuum
background; it is not the required uniform theorem over this regulator's
entire admitted set. Edwards, Heller and Narayanan,
[hep-lat/9806011](https://arxiv.org/abs/hep-lat/9806011), report finite-lattice
adjoint indices not equal to four times the fundamental index. Their
ensemble observation is not a counterexample under this packet's specific
small cap, but rules out invoking reality alone as a general proof.

The more recent primary theorem of Aoki, Fukaya, Furuta, Matsuo, Onogi and
Yamaguchi, [*The index of lattice Dirac operators and K-theory*,
Letters in Mathematical Physics 116, 57 (2026), sections 3.3–3.4,
Theorems 3.6–3.8](https://link.springer.com/article/10.1007/s11005-026-02080-w),
gives a rigorous equality of the continuum index and the negative-mass
Wilson eta invariant at sufficiently small finite lattice spacing. Its
input includes one fixed smooth bundle and a smooth generalized parallel
transport on a neighborhood of the continuum diagonal; the lattice links
are restrictions of these data. The existence threshold for the lattice
spacing belongs to these fixed data. The theorem supplies a strong possible
continuum anchor, but it does not state a bound uniform over arbitrary
links satisfying this packet's plaquette cap. Transferring that theorem
also requires matching its mass scaling to the literal donor Wilson kernel.
Neither this theorem nor the old continuum-limit result supplies the missing
admitted-component deformation by itself.

Consequently the Z4 Jacobian and an all-sector nonperturbative no-additive-mass
theorem remain open here. No topological components or saturated sources are
removed to make the Jacobian trivial.

## 5. Regularity cost of a positive-type admissibility weight

Creutz, [hep-lat/0409017v2, pages 2–4](https://arxiv.org/pdf/hep-lat/0409017),
assumes a single-plaquette nonnegative weight analytic in a neighborhood of
the identity. Positivity makes its Fourier coefficients nonnegative;
analytic continuation then excludes an open region of zero weight.

A smooth compact-support autocorrelation weight is outside that analyticity
hypothesis. Its positive-type property can therefore coexist with strict
admissibility. This resolves only the pure-gauge finite-cutoff design issue.
One must separately check the regularity used by the intended RG theorem;
analytic Wilson-action estimates cannot be imported merely from the shared
quadratic small-field term.

## Next supplier

For C14/C18 and D, construct the actual adjoint Majorana full-density
comparison and the original normalization bounds with the rates in sections
1–2, then prove the graded reflection domain. For the proposed mass-protected
route to B08, settle the admitted-set index statement in section 4 or prove
an alternative all-sector axial Ward argument. The finite positive measure
and local kernel construction are meaningful prerequisites, but neither
finishes those suppliers.

## Verification performed

The ten pinned Lean sources in the manifest were fetched and read. For every
retrieved UTF-8 content, Python `hashlib.sha1` recomputed the Git blob object
hash from `b"blob " + str(len(content_bytes)).encode() + b"\0" + content_bytes`.
All ten hashes matched the API blob hashes in the manifest. This verifies
source identity, not Lean elaboration or the missing Majorana transfers.
No Lean build was run.
