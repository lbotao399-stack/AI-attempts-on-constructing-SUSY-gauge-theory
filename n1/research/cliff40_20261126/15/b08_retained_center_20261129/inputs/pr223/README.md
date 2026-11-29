# Full electric columns and current-relative signed remainders

30 November 2026, Asia/Shanghai. Issue [149](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/149), task `cliff40-15`, original Wilson–Majorana B08.3.

On the forest mass interval below, the complete electric current now has a squared thermal-column bound `C V`, with `V=N^3` and a volume-independent constant, including every Gaussian density contact. The previous bound was `C V^2`. On the full signed mass cap the new bound is `C V(1+V/beta^2)`. These estimates strengthen the original complete-current lower bound at `t=N/3` and give smaller integrated errors for the entire signed Ward force, numerator and determinant.

The reviewed construction score remains **1011/25 = 40.44**. The requested 40.50 is not reached: the retained physical numerator signs and admissible tuned masses remain open. No criterion, weight, ledger or assessment is changed.

## Exact results

Throughout, `3|N`, `N>=36`, `beta_N=4 log N`, with the original compact links, oriented adjoint Majorana measure, antiperiodic temporal fermions and complete four-spinor source. The original denominator is

\[
 N^3Z_Nc_2(N/3)=\sum_a\left\|
 T^{(N/3-2)/2}(T_{\chi_a^E}+T_{\chi_a^B})
 T^{(2N/3-2)/2}\right\|_2^2.
\]

| Quantity at the original cut | Inherited bound | New bound |
|---|---:|---:|
| Electric squared thermal-column volume dependence on the forest interval | `V^2` | `V` |
| Upper rate of `-log c_2(N/3)/(N log N)` on the full cap | 18 | 15 |
| Same upper rate on the forest interval | 6 | 4 |
| Omitted full force/current error for total center disagreement above `2N`, divided by the actual complete current | rate -1 | rate -3 |
| Two-history numerator plus determinant error, divided by the actual `c_2(N/3)^2` | area `4N` per history; rate -2 | area `3N` per history; rate -5/2 |

The full cap is `|m|<=1/2592`. The forest interval is

\[
 \max\left(-\frac1{2592},-\frac3{25\log N}\right)
 \le m\le\frac1{2592}.
\]

Every rate in the table is a uniform upper limit as `N` tends to infinity along the original admitted periods, at speed `N log N`. It is not a finite-cutoff numerical certificate. The mass is the original bare Wilson mass.

The full force/current source has the explicit coefficient bounds

\[
 \begin{aligned}
 \text{Grassmann degree two}&\le(18662400\beta+746496)N^6,\\
 \text{Grassmann degree four}&\le895795200N^6.
 \end{aligned}
\]

These retain both differentiated currents, all incident Wilson plaquettes, both fermion hopping orientations and every four-gluino term. The full-domain Haar identity is established before splitting the center-area event, so no derivative of a discontinuous restriction is dropped.

## Calculation

1. [Gaussian coefficient locality](gaussian_electric_locality.md): the actual positive one-particle conjugation matrix and its first two link derivatives have uniform summable spatial decay. The scalar connection is computed from the exact canonical determinant normalization.
2. [Odd differential operator calculation](odd_differential_lemma.md): the complete anticommutator retains coefficient derivatives, second derivatives and same-link Lie brackets. Odd cubic contacts have a squared norm bounded by the spatial volume.
3. [Physical electric columns and the two thermal arcs](complete_electric_column_and_cut_rate.md): applies those lemmas to the original electric source, proves the improved graph bound, and uses unequal energy intervals at `t=N/3` to obtain the rates 4 and 15. The complete electric–magnetic interference remains.
4. [Full force/current inventory](full_force_current_inventory.md) and [initial signed tail bridge](force_center_tail_bridge.md): identify the actual insertion to which the imported cofactor theorem applies. The bridge first records the inherited current rate 6; Section 6 of the new column proof strengthens its consequence using rate 4.

The original two independent gauge histories are retained in the numerator and determinant. All continuous adjoint fields and all flat center lifts remain integrated in the retained center sum. No nonnegative raw current measure, common-history replacement or electric-only denominator is introduced.

## Inputs, authors and review

- Direct Ward parent: PR 221, `673c63e3422c158c5b1def06541a77e08d8e5579`, tree `d20727d58ed1eeb38ec66d001dd252f1268a8dfb`.
- Cross-branch source: PR 207, `9b2b66c2bf155a6590552a8bd86e509806048b42`, used at that exact reviewed scope. Source copies and their original Git blobs are recorded in [source_registry.json](source_registry.json).
- A live read also observed PR 207 advance to `fc3cbea07da5112a93ab9f8d312625fe4b1859ad`. Its new fixed-period weak-coupling electric response and restricted-orbit calculations neither duplicate nor enter this proof. The imported premises remain pinned to the earlier commit.
- Human operator: Li Botao. Actual AI system: ChatGPT, GPT-6 Astra Pro. Gaussian locality and first tail bridge: `/root/forest_mass_route`. Exact force inventory and differential lemma: `/root/force_current_estimate`. Physical application, graph estimate, unequal-arc propagation and integration: `/root`.
- Distinct nonauthor internal AI review: `/root/acceptance_audit`, recorded in [reviews/](reviews/). This is not external human refereeing or machine-checked analytic proof.

The independent BV/QME lane remains at its own branch; no source or modification from it is imported.

## Verification and next physical quantity

Run from the repository root:

```sh
python3 -I -B n1/research/cliff40_20261126/15/b08_canonical_current_20261130/verify_packet.py --replay
```

The finite checker uses exact SU(2) quaternion vector fields, all four source-spinor outputs, the full two-mode Fock algebra and a full four-mode cubic locality check. Omitting first coefficient derivatives, second coefficient derivatives or Lie brackets produces a nonzero result on exact unit quaternions. There are **two primary finite algebra groups**. Source and review byte checks, bound arithmetic and repeated replays are recorded separately.

The required next quantity is the signed surviving force/current integral, followed by the physical numerator signs and determinant at the same mass. The estimates above control its omitted part; they do not establish the sign or smallness of the retained part. The original requirement remains `delta_N(m_N)!=0` and `N mathfrak m_N(m_N,g_N)->0`. No original interacting period-36 gauge integral was evaluated.
