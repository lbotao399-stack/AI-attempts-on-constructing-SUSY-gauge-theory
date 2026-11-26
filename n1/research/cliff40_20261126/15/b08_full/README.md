# B08 continuation: physical-current admission and complete coarse transport

26 November 2026, America/Los_Angeles. Human operator: Li Botao
(`lbotao399-stack`). Actual AI system: ChatGPT, GPT-6 Astra Pro,
coordinating `/root` with separately tasked `b08_coarse_integral`,
`b08_connected_transfer`, and `b08_physical_slope` authors/reviewers.
Issue149 / `cliff40-15`, continuing the original Wilson B08 work in
Issue104 and PR166. The original Ward condition retains its PR75
Claude Code (`claude-fable-5-2`) attribution.

- Inspected main: `96ed5dd0ef900f1f511f68ef41460427bc97c39f`.
- Parent scientific packet: `ccb6a64cf2389a91575fad98a52d820d5fbf77ad`.
- Bounded output: `n1/research/cliff40_20261126/15/b08_full/`.
- Frozen B08 acceptance: `b1ad828db63243a62941cc7416fe970710ffc654`.

**B08 remains open. The accepted Wilson score remains 40.**
The packet closes the previously stated physical-current source-map
admission gap, supplies the nonlinear action-defect and current-Ward
sources on a smaller common domain, and proves exact transport and
auxiliary-mask identities for the complete coarse integrals.
It also determines the reference mass window needed for a uniform
canonically scaled determinant margin. These results do not establish
the interacting raw current determinant or its critical trajectory.

## Six results, with their exact scopes

| Calculation | New result | Scope retained |
|---|---|---|
| [Physical-current joint domain](connected/physical_current_joint_domain.md) | All twelve colored and twenty-four physical current source components have an explicit admission in the actual one-copy connected logarithm. Their mass, bare-coupling and coarse responses have one common bound `b/2`. | Full compact fine integral, complete source polynomial, actual canonical first law, and its admitted real coarse family. No full coarse integral or automatic nonlinear Ward-defect-source admission. |
| [Nonlinear action-defect and current-Ward domain](nonlinear/complete_nonlinear_source_domain.md) | The entire `B_0`, including its cubic, and all `g Q_xi chi`, `g Q_xi S_mu`, `g Q_xi T_0` sources enter an explicit complete fine interaction. Its generated mass/beta/source dependence is proved before full compact gauge integration, with final connected bound `b/2`. | A different smaller positive domain. The covariance is frozen and the entire mass displacement is retained as an interaction. No automatic enlargement of the separate saturation theorem, repeated Ward variation, or full coarse signal comparison. |
| [Complete physical-current saturation](saturation/physical_current_saturation.md) | The new actual physical source family can be fully saturated and physically normalized, with all mixed response coefficients, whenever `b V_c/2<log2`. The original conditional determinant readout has an explicit complete bound. | A finite-volume conditional conclusion. It is not a lower determinant bound or a cofinal logarithmic-coupling result. |
| [Direct canonical-kernel transport](canonical/canonical_kernel_transport.md) | Changing `s` original fine links affects at most `16s` coarse factors; the complete downstream comparison and its first normalized beta response have explicit oscillation bounds with no exponential beta cost. | The same canonical 81-path law as the physical-current theorem, on all real compact fields. The changing-source term and a global downstream oscillation supplier remain. October mask factorization does not transfer. |
| [Full coarse transport and masks](coarse/full_coarse_transport.md) | An all-tag downstream Haar coupling replaces the fixed-terminal exponential cost by local oscillations. After complete auxiliary saturation, every exact noise-mask sector is its Bernoulli weight times the entire original physical source polynomial. | The original October branches and fixed kernel choices remain. Signed downstream densities still need their full oscillation/source comparison. Fine-field bad events and output-coupling observables are not independent masks. |
| [Reference signal mass window](slope/reference_signal_mass_window.md) | Complete reference channels have explicit exponential upper bounds in `N abs(log(1+m))`. Together with the prior lower bound, a uniform positive `N^9 delta_ref` margin is equivalent to bounded `N abs(m_N)`. | The full compact weak-coupling reference, with every momentum, image and harmonic term. No claim that the interacting signal has the same decay. |

## 1. The missing physical source admission is now supplied

The complete current map contains the original `chi`, all four
`S_mu`, and `T_0`, together with all canonical colored sources.
It is substituted before fine Majorana integration. Its compact
row and rooted prices are

\[
 \operatorname{row}(F)\le e^{a+3s}+66\sqrt3 e^{33a+6s},
 \qquad
 \operatorname{root}(F)\le e^{a+3s}+2178\sqrt3 e^{33a+6s}.
\]

The support, coefficient radius and matrix-atom norms are the
inherited ones explained in the proof. The full mixed and contact
coefficient conversions are exactly `36*12=432` and `36^2/2=648`.
No colored/physical contact or source degree is dropped.

The actual normalized canonical gauge kernel obeys

\[
 \left\|\log\frac{K_{\beta+\delta_\beta}}{K_\beta}\right\|_{r_\beta}
 \le r_\beta-\log(2-e^{r_\beta})\le3r_\beta,
 \qquad 0<r_\beta\le\frac14.
\]

The normalizer in this equation depends on the original fine field
and remains in the calculation. The weak-factor norm is a supremum
over real compact integrated fields and a complete external-parameter
series; it does not claim a uniform complex fine-link disk at large
beta. The common coarse radius uses `beta+r_beta`, so the complete
mixed coupling/coarse term is included.

The source, mass, bare-coupling and joint coarse families each use
`b/16`, giving the exact elementary budget

\[
                         b/4+4(b/16)=b/2.
\]

Both existing connected tree inductions apply on this common
domain. The new radii and all mixed factorial prices are explicit
in the physical-current proof.

## 2. The nonlinear insertions and their mass response

The original `B_0` contains all 2592 linear words, with total absolute
word coefficient budget 192, and its complete point-split cubic.
The new theorem retains their full 121-vertex support. It also
retains all six current-Ward families on their full 33-vertex
supports, including their scalar-in-fermions curvature-square terms.

The original Ward parameter `xi` is a commuting four-spinor, and
`Q_xi` is odd. Thus `B_0` has an odd source and the even `g Q_xi`
current variations have commuting sources. Every source component,
all source powers and the original source-left signs are retained.

The exact mass identity is used before the fine Gaussian integral:

\[
 e^{-\psi^TC D_W(m+\delta_m)\psi/2}
 =e^{-\psi^TC D_W(m)\psi/2}
                 e^{-\delta_m\psi^TC\psi/2}.
\]

The covariance and Pfaffian on the right are frozen at the real
center. The complete mass displacement, nonlinear `B_0` source and
all commuting current-Ward sources form one small fine interaction.
The pinned complete interaction theorem then proves the generated
logarithm's full mass/beta/source dependence. This avoids assuming
that an already generated interaction is mass independent.

The fine theorem gives its full bound

\[
 \|W\|^{\rm rooted}_{4a,2,s;\,\mathrm{all\ marks}}
 \le\frac{C_F\varepsilon_*}{1-8B_f\varepsilon_*}
 \le2C_F\varepsilon_* .
\]

All constants and positive radii are explicitly fixed in the linked
proof. Every power of the original `1/beta` terms is paid by
`1/(beta-r_beta)`. Redoing the one-copy parameter choice at the
smaller support exponent admits this entire generated interaction
with budget `b/16`. Together with the linear sources and both
gauge-parameter families, the final complete connected budget is
again `b/4+4(b/16)=b/2`. The mass term is already inside `W` and
is not counted a second time.

The fixed truncation geometries in these constants are independent
of physical volume. Hence an independently supplied compensator
`|delta_m(N)|<=c K_0/log N` enters this first-step mass disk whenever
`log N>=c K_0/r_m`, subject also to the original real intake and
small-coupling conditions. This does not construct that compensator
or determine a critical trajectory.

In any subsequent physical source-empty normalization, all colored
and physical odd sources and all commuting current-Ward sources are set to
zero. Mass, beta and coarse parameter marks remain. In particular
the scalar current-Ward coefficients are physical source terms and
are not divided out. The existing current-only saturation result
below retains its own original domain and scope.

## 3. Complete physical saturation on the stated finite domain

At identity coarse center the prior normalized reference Gaussian
map is contractive at retained radius two. Its frozen-reference
application to the newly admitted physical current family yields

\[
 \left\|
 \frac{\mathcal Z_{\rm conditional}(\eta)}
      {\mathcal Z_{\rm conditional}(0)}-1
       \right\|_{r_\eta,r_m,r_\beta,\sigma_{\rm coarse}}
 \le e^{bV_c/2}-1,
 \qquad bV_c/2<\log2.
\]

The shared source-empty/nonempty coefficient budget gives this
constant without an additional reciprocal loss. It also proves a
positive conditional physical normalization on the real part of
this finite domain. That positivity is a conclusion of this
application, not a newly imposed prerequisite for the direct
physical Ward ratio.

Every mixed derivative is controlled at the actual mass, bare-beta
and coarse radii. The original two-copy determinant readout gives
the squared bound, multiplied by `r_eta^(-4)` and the appropriate
mixed Cauchy factorials. This is an upper estimate. It supplies no
nonzero current determinant or sign of its mass slope.

The global physical denominator has two independent coarse integrals:

\[
 \iint dH(\bar U)dH(\bar U')
 [\widehat c_1(\bar U)\widehat\tau_2(\bar U')
  -\widehat c_2(\bar U)\widehat\tau_1(\bar U')].
\]

It cannot be replaced by a conditional determinant at one coarse
background. Increasing the volume by rechoosing `b` also changes
the admitted coupling and radii; that operation does not establish
the prescribed `g_N^2=K_0/log N` trajectory.

## 4. What exact downstream integration removes

The October kernels in this component are the original tagged
`StepData` kernels. They are not identified with the canonical
81-path law used by the source and saturation components.
Their complete original physical marginals agree after exact
auxiliary integration. A canonical conditional source radius does
not by itself supply the October downstream oscillation norm;
that transfer requires a proved comparison on the actual history.

The exact all-tag noise coupling gives

\[
 \|T_\beta F(V)-T_\beta F(\widetilde V)\|
 \le\sum_{e\in E}\operatorname{osc}_e F,
 \qquad |E|\le4[2(R+L)+3]^4s,
\]

when the inputs differ on `s` links. The first coupling response
contains explicit one-link and two-link oscillations; it has no
exponential downstream-coupling factor. If the source function
changes with the repaired input, its separate complete difference
must be retained before applying this kernel estimate.

For an original physical source polynomial, complete auxiliary
Majorana integration first gives exactly one for every Gaussian
block, including singular lifted strata in other integration
orders. Conditional on any tag, the noises are independent with
input-independent law. Therefore at every finite depth,

\[
 \mathcal Z_{\{A_\ell\}}(\eta)
 =\left[\prod_\ell
 p_\ell^{|A_\ell|}(1-p_\ell)^{n_\ell-|A_\ell|}\right]
                                  \mathcal Z(\eta).
\]

Every source coefficient and every mask is retained. This is an
identity of raw signed integrals. Its common factor cancels from
the original Ward ratio and all mass/coupling derivatives wherever
the raw determinant is nonzero. The weak Ward derivative of the
whole tagged block includes the kernel, moving-mask and branch-jump
terms together. The statement neither assigns an independent
Bernoulli law to fine-field bad events nor supplies the actual
output-coupling coordinate.

For general downstream data the result is a quantitative comparison
interface, with its remaining signed oscillation supplier explicit.
It implements the downstream-integration repair suggested by the
cross-family AI review of the older fixed-terminal cost on Issue149.

## 5. Direct transport on the same canonical law

The canonical 81-path kernel also factors over coarse bonds, but
its factors retain the norm of the actual fine-path mean. A direct
coupling therefore gives the corresponding exact comparison on
all real compact fields, without identifying the two gauge laws:

\[
 \|T_\beta F(U)-T_\beta F(\widetilde U)\|
 \le\sum_{e\in E}\operatorname{osc}_eF,
 \qquad |E|\le16s.
\]

The normalized first response satisfies

\[
 \|\partial_\beta T_\beta F-T_\beta\partial_\beta F\|
 \le\frac12\sum_e\operatorname{osc}_eF.
\]

The repaired-input response has both affected normalized scores
and the unaffected mixed oscillations. All mass marks and every
higher coupling mark are included, with an explicit finite-volume
factor for the latter. When the input repair also changes the
source function, its separate complete difference remains.

This applies directly to the same canonical map as the admitted
physical-current algebra. Its fixed-center Taylor radius still
does not establish the global oscillations needed here. The
canonical noise law depends on its fine-path mean, so the October
Bernoulli mask identity is not imported into this theorem.

## 6. The reference must be centered at its signal scale

For the complete compact reference, throughout `3|N`, `N>=9` and
`|m|<=1/2592`, the new estimate is

\[
 0<N^9\delta_{N,0}(m)
 \le5\cdot10^{24}[1+N|\log(1+m)|]
                       e^{-2N|\log(1+m)|/3}.
\]

Combined with the preceding explicit lower bound, it proves

\[
 \inf_N N^9\delta_{N,0}(m_N)>0
 \quad\Longleftrightarrow\quad
 \sup_N N|m_N|<\infty.
\]

This equivalence concerns a uniform canonically scaled reference
margin. It does not prohibit comparisons that explicitly track
smaller signals. If a bare sequence obeys `m_N<=-c K_0/log N` with
a fixed positive `c`, then

\[
 N^9\delta_{N,0}(m_N)
 \le15\cdot10^{24}
              e^{-cK_0N/(3\log N)}.
\]

Thus a bounded multiplicative comparison with that unshifted
reference cannot transfer a nonzero canonically scaled interacting
signal. A mass-centered reference must retain its opposite
compensating interaction and all its source/mass/coupling marks.
The nonlinear theorem supplies first-fine-integral admission when
that interaction fits its mass radius. Its actual signal-scale
comparison after the full coarse integral is still unproved.

PR81's ordered roots for every sufficiently large fixed period and
PR163's period-42 slope/coupling results are prior inputs, not new
claims. PR163 was checked at
`75d2ad24f5286de2ec1d7771bee6eb6f4d031c88`; its subsequent C14
temporal/Hankel contributions do not supply the missing B08 estimate.

## Verification and separate reviews

Run from this packet:

```sh
python3 -I -B reproduce.py --check
```

| Component | Exact checks | Main finite checks |
|---|---:|---|
| Physical-current joint domain | 15549 | Full 36-source matrices and contacts, all clover supports, normalized beta series and mixed radii |
| Nonlinear action-defect and current-Ward domain | 90093 | All 65536 exterior labels with all twelve fine integration coordinates, complete cubic/commuting-source contacts, generated mass/beta coefficients, exact source parity and radius budgets |
| Complete physical-current saturation | 81495 | All 65536 labels of a complete 16-source auxiliary polynomial with all 12 integration coordinates, normalization, full-spinor determinant readout and mixed jets |
| Direct canonical-kernel transport | 143859 | Complete support incidence, all 4096 labels of a twelve-source polynomial, both affected normalized scores, mixed oscillations and input-dependent source terms |
| Full coarse transport | 184963 | Complete tagged-kernel coupling, all finite mask sectors, full source saturation including singular coefficients, normalized response and tail constants |
| Reference mass window | 2349 | All clover planes/spinor entries, Wilson dispersion, both images, spatial shells and all constants |

The finite examples are explicitly distinguished from analytic
all-volume/all-depth assertions. Every component has an attributed
review by an agent distinct from its author. Shared authorship of
imported earlier results is disclosed. These are internal AI reviews,
not external human refereeing or proof-assistant certification.
The upstream `.lean` files are pinned source inputs; no new Lean
declaration is claimed. The replay environment is Python 3.12.14
and SymPy 1.14.0. Source registries and the packet manifest identify
every final file.

Direct component receipts use paths relative to their component root.
The nested connected secondary receipt and saturation receipt also
use their respective component roots. The coarse review receipt
explicitly uses paths relative to its `review/` directory. Immutable
source copies retain their original upstream relative-link context,
as identified by each source registry; their bytes are unchanged.

## Remaining B08 calculation

Use the admitted physical-current and marked source algebra to bound
the full two-coarse-field current comparison at its signal scale,
with the actual compensating relevant interaction. The auxiliary
noise masks can be integrated exactly for original physical
observables; this removes that particular artificial comparison
cost, but leaves the physical fine-field interactions.

The original raw determinant margin, endpoint signs, physical mass
slope and required trajectory-domain bounds remain. The common
physical partition cancels from the Ward ratio. Original RC at
prescribed bare coupling remains distinct from fixed-output RC'.
Full C15 is not inserted as a new prerequisite of a sufficient
direct B08 argument. No frozen criterion, score, prior proof or
task ownership is changed by this packet.
