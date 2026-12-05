# One-copy adjoint Majorana canonical source map and a truly middle padded magnetic test

This supplies a one-copy ordinary AP coherent-state comparison, not a square root of a two-flavour determinant. It identifies a **specific local Euclidean magnetic curvature–gluino polarization and its correct reflected adjoint**. Electric clovers, transported multi-slice words, or arbitrary linear combinations of the project's Ward current still require their actual source map. No ambient norm lower or score increase is claimed.

## Literal oriented AP skew and canonical transfer

In the basis used for the exact Ns=1 pilots, let \(\lambda_t=(u_t,v_t)\) in the \(\gamma_4=\operatorname{diag}(I,-I)\) grades and \(C=\begin{psmallmatrix}0&I\\-I&0\end{psmallmatrix}\). These grades have the same \(d=2\,\dim(\mathrm{Ad})\,N_s^3\) components; one canonical Fock space has \(d\) ordinary complex modes, representing the one-copy \(2d\) Majorana Grassmann variables. With real orthogonal adjoint spatial shifts \(R_i\) and symmetric complex off-diagonal gamma blocks \(A_i\), the on-slice Wilson matrix is
\[
 D_{\rm sp+diag}(t)=
 \begin{pmatrix} B_t&K_t\\-K_t^\dagger&B_t\end{pmatrix},\quad
 B_t=(1+m)I+\tfrac12\sum_{i=1}^3(I-R_i)^T(I-R_i),\quad
 K_t=\tfrac12\sum_i A_i(R_i-R_i^T),\quad K_t^T=-K_t .
\]
The tensor convention in the last term is spin times spatial/color; \(B_t\) acts identically on the two spin entries of each time grade. In particular \(B_t\) is real symmetric \(>0\) for \(m>-1\). Write \(R_t\) for the actual real orthogonal one-time-step temporal adjoint transport, without inserting the AP sign into the operator. Then the literal exponent \(-\frac12\lambda^T C D\lambda\) is
\[
 \sum_t\left(-u_t^TB_tv_t-\tfrac12u_t^T\overline{K_t}u_t
                 +\tfrac12v_t^TK_tv_t
                 +u_t^T R_t v_{t+1}\right),
 \qquad v_{N_t}=-v_0,
\]
with the same wrap convention for the full Grassmann variables. The \(C D\) transpose signs are responsible for the opposite pair kernels; no Pfaffian phase has been discarded.

Set \(\bar\xi_t=B_t^{1/2}u_t,\ \xi_t=B_t^{1/2}v_t,\ Z_t=B_t^{-1/2}K_t B_t^{-1/2}\). The measure contributes \(\prod_t\det B_t\) and the on-site coherent factor is \(e^{-\bar\xi_t^T\xi_t}\). The **actual one-copy step** has coherent kernel
\[
 \sqrt{\det B_t\det B_{t+1}}\,
 e^{-\bar\xi_t^T\bar Z_t\bar\xi_t/2}
 e^{\bar\xi_t^TB_t^{-1/2}R_tB_{t+1}^{-1/2}\xi_{t+1}}
 e^{+\xi_{t+1}^T Z_{t+1}\xi_{t+1}/2}.
\]
Its operator is \(F_t^\dagger\Gamma(R_t)F_{t+1}\) with
\[
 F_t=\sqrt{\det B_t}\,\Gamma(B_t^{-1/2})\,
        \exp(\tfrac12\,a^TZ_ta),
\]
where \(\Gamma\) is fermionic number-conserving second quantization. The pair creation factor is the actual adjoint of the pair annihilation factor, since adjoint reverses the order of the two \(a\)'s and hence gives the minus sign in front of \(\bar Z\). Normally ordered coherent kernels multiply by Grassmann convolution and their ordinary closed trace inserts the terminal minus on the coherent fermion coordinate. This is exactly the original AP seam. Orient the Berezin measure by the large positive real mass reference; both sides are the same algebraic Grassmann contraction, including its sign, not a comparison of magnitudes. Inserting real gauge-link histories \(R_t\) and multiplying by the original Wilson weight does not change the pointwise identity.

For full gauge integration, the pure-electric Wilson kernel on one step is the positive character convolution on each spatial link, with the corresponding real magnetic spatial weight as a half-factor at each endpoint. The chronological \(R_t\) actions are the finite second quantized gauge rotations. Integrating actual temporal links is Gauss projection, and \(F\) is covariant under it; equivalently the physical step is the Gauss restriction of \(F^\dagger(\mathcal T_{\rm electric}\otimes I_\mathscr F)F\), with the real spatial Wilson half-weights included. Thus this is compatible with the actual positive physical link transfer and ordinary thermal trace, not with replacing the Pfaffian measure by a different vacuum. The derivation mirrors the coherent-state mechanism of [Lüscher's Wilson transfer paper](https://bib-pubdb1.desy.de/record/396349), but the displayed skew, half-size Fock variables and source ordering are for **one** Majorana copy.

## Actual source and middle time, including exact ordering

For real gauge-covariant spatial curvature coefficient \(f_t\) (e.g. our selected spin component of the local adjoint \(12\) clover), the literal upper Euclidean mark is
\[
 u_t^T f_t=\bar\xi_t^T B_t^{-1/2} f_t.
\]
At its actual time it maps to the canonical creation insertion \(L_{\rm mag}(t)=a^\dagger(B_t^{-1/2}f_t)\), not to an undressed canonical Clifford generator with the same bare coefficients. The reflected source \(-v_s^T f_s\) uses the same real coefficient/adjoint gauge frame. At distinct ordered times \(t<s\), the physical ordered product \((-v_s^T f_s)(u_t^T f_t)\) anticommutes to the positive earlier-creation/later-annihilation coherent order. This produces the ordinary trace with \(L_{\rm mag}\) at the earlier time and \(L_{\rm mag}^\dagger\) at the later time. In particular its positivity may be expressed as the two-arc HS norm with **that orientation**; replacing it by a self-adjoint real combination or swapping the arcs requires the actual corresponding pair of physical sources. Coincident upper/lower fields need their original normal-order/contact prescription; none is used here.

If a real analytic gauge-invariant amplitude \(p(q_0)\) is defined on this **same actual source-center slice**, \(a^\dagger(B_t^{-1/2}p(q_0) f_t)\) is a genuinely legal bounded gauge-invariant odd middle insertion at finite volume. For its expressly padded word put the actual adjacent transfer factors on both sides, \(O=T L_{\rm mag,p} T\). For nonoverlapping marks at center separation \(r\ge2\), the legal ordinary AP pairing is exactly
\[
 \frac{\operatorname{Tr}_{\rm phys}(T^{N_t-r-2}\,O\,T^{r-2}\,O^\dagger)}{N_s^3Z_N}
     =\frac{\operatorname{Tr}_{\rm phys}(T^{N_t-r} L_{\rm mag,p}\,T^r L_{\rm mag,p}^\dagger)}{N_s^3Z_N}.
\]
Both padding factors are accounted for; if there are endpoint contacts at equality use a genuinely larger legal \(r\). No inverse of \(T\), unpadded contact term, or separate short-clock partition is introduced. This is an exact canonical padded embedding for this **explicit local magnetic source polarization**. It does not identify our older outer atom or conditional transported multi-time half-word with a middle multiplication: transporting color from another slice moves genuine source data along a Wilson path, and an outer gate has a different placement even if its smoothed conditional overlap is excellent. Nor does the statement identify every term of the project's full Ward current; its electric clovers, source normal ordering/contact completion and any signed combination of rows must retain their own exact kernel alternatives. A match of the project's already accepted local magnetic component is conditional only on having exactly this displayed literal coefficient and reflection convention.

## Independent exact complete phase replay

At \(N_s=1,N_t=10,m=-1/2592\), use the same rational nonflat spatial-link fixtures as the odd pilots. In one fixture temporal links are identity; the second uses noncommuting rational adjoint temporal rotations in reflected pairs, and a genuinely transported curvature source whose inverse color path is nontrivial. There are four reflected marked words in each fixture: local midpoint, fixed shortest, transported shortest, and a mixed midpoint/transported word. Direct complete original-order 120/122 Gaussian-integer skew Pfaffians are computed before any canonical trace comparison.

For an **independent computational path**, use non-unitarily normalized coherent variables \(\bar\eta_t=u_t,\ \eta_t=B_tv_t\). The ordinary 64-state matrices then use \(\Gamma(R_t B_{t+1}^{-1})\), pair creation using \(-\bar K_t\), pair annihilation using \(B_{t+1}^{-1}K_{t+1}B_{t+1}^{-1}\), and the actual local adjoint annihilation coefficient \(B_s^{-1}f_s\). This is the same Grassmann integral by rational changes of variables, with \(\prod\det B_t\) retained. No explicit matrix square-root arithmetic or sign inference was needed. Comparing exact reductions modulo three primes splitting \(i\), two fixtures and five raw values each yields **30 exact raw phase trace checks**. The modulo checks are implementation tests accompanying the symbolic identity, not a floating-point proof from apparent agreement.

Exact runner: check_X3_one_copy_AP_canonical_source_map.mjs. Primary Dirac coherent-state precedent and ordinary anticyclic trace reconstruction: [Lüscher DESY preprint, Prop. 2 and App. A](https://bib-pubdb1.desy.de/record/396349/files/7611148.pdf).


## Executed genuine middle analytic padding and conditional norm

The independent canonical replay was extended to the **actual sewn** \(T_{t-1,t} L_t T_{t,t+1}\) and reflected partner, not merely comparison of unpadded traces. For \(p(q_0)=(1+q_0^2)/2\), it uses the actual source-center spatial link. In the mixed \(r=3\) traversal the right gate is evaluated on the true fixed interior \(A=(63,16,0,0)/65\) slice, **not** on the outer released atom used to transport its color. That transported mixed fixture is only a finite multi-time ordering test; the bounded local canonical identification above concerns the literal **local** midpoint mark. The two legal nonoverlapping word tests are \(r=5\) and \(r=3\). The reflected \(r=1\) Euclidean mark is expressly not relabeled as two disjoint padded words. All **12 additional exact matrix trace vs signed skew checks** passed over the same fixtures and primes. Replay: check_X3_native_actual_middle_padded_trace.mjs.

The previously certified true signed spatial-Haar conditional already supplies the actual real local \(r=5\) marked raw Gram at times 2 and 7. Inserting this analytic gate at those very same local source centers, and using the now checked magnetic canonical map with its true two-step padding, gives the following phase-preserving conditional comparison (old and new are distinct center source amplitudes):

| Same one-copy canonical magnetic word, \(r=5\) | True conditional reflected norm/covariance |
|---|---:|
| Ungated local padded magnet | \(0.00018860868279852788201053105\ldots\) |
| True analytic middle gate \(p=(1+q_0^2)/2\) | \(0.00014644814694927706401377511\ldots\) |
| Actual ungated/gated mixed word | \(0.00016619547602413296739626170\ldots\) |
| Physical norm² of their difference | \(0.00000266587769953901123178276\ldots\) |

The gated squared norm is \(77.6465562329\%\) of the ungated value; the true difference norm² is \(1.41344378211\%\) relative to ungated. Both statements use the same full conditional signed \(Z\), not a new short-clock or gauge-only norm. These numbers use the *local* actual magnetic words at their verified centers; they cannot be transferred to the older outer-cap transported-source Gram or the full Ward observable merely by similar notation. Replay: check_X3_native_actual_middle_analytic_norm.mjs takes the previously archived analytic raw interval Gram. Full directed intervals and exact modular check counts:

```json
{
  "paddedChecks": [
    {
      "p": 65537,
      "fixture": 0,
      "rawPositiveNormalTraceResidue": 62546,
      "checks": 5,
      "legal": 2
    },
    {
      "p": 65537,
      "fixture": 1,
      "rawPositiveNormalTraceResidue": 40222,
      "checks": 5,
      "legal": 2
    },
    {
      "p": 40961,
      "fixture": 0,
      "rawPositiveNormalTraceResidue": 19531,
      "checks": 5,
      "legal": 2
    },
    {
      "p": 40961,
      "fixture": 1,
      "rawPositiveNormalTraceResidue": 41,
      "checks": 5,
      "legal": 2
    },
    {
      "p": 786433,
      "fixture": 0,
      "rawPositiveNormalTraceResidue": 775082,
      "checks": 5,
      "legal": 2
    },
    {
      "p": 786433,
      "fixture": 1,
      "rawPositiveNormalTraceResidue": 253828,
      "checks": 5,
      "legal": 2
    }
  ],
  "middleNorm": [
    {
      "plain": [
        "0.00018860868279852788201053105",
        "0.00018860868279852788201053106"
      ],
      "middleEvenAnalytic": [
        "0.00014644814694927706401377511",
        "0.00014644814694927706401377512"
      ],
      "mixed": [
        "0.00016619547602413296739626170",
        "0.00016619547602413296739626171"
      ],
      "difference": [
        "0.00000266587769953901123178276",
        "0.00000266587769953901123178277"
      ],
      "relative": [
        "0.01413443782111932967685336373",
        "0.01413443782111932967685336526"
      ],
      "ratio": [
        "0.77646556232892642276743922547",
        "0.77646556232892642276743922615"
      ]
    }
  ]
}
```


### How a genuine electric clover would enter the positive-clock canonical word

The same one-copy coherent identity gives a constructive **sewn** prescription before hypothesizing that an electric part reduces to a middle product. Write an actual literal ordered, noncontact, linear Euclidean source as \(u_t^Tf_t+v_t^Tg_t\), where \(f_t,g_t\) are the exact gauge-link coefficients (including their spin phases and endpoints). At fixed adjacent link histories the two coherent insertions are \(a^\dagger(B_t^{-1/2}f_t)\) and \(a(B_t^{-1/2}g_t)\) in their established \(\bar\xi_t\)-left and \(\xi_t\)-right order, with the physical reflected adjoint applied to the chosen mark. A whole electric clover can depend on both neighboring slice links and the two temporal transports. To keep it, insert its actual \(f_t,g_t\) **inside** the two-step gauge-link convolution:
\[
 O_F(x_{t-1},x_{t+1})=
  \int dx_t\,dU_{t-1}\,dU_t\;
  \mathcal T_{t-1,t}(x_{t-1},x_t;U_{t-1})\,
  [a^\dagger(B_t^{-1/2}f_t)+a(B_t^{-1/2}g_t)]\,
  \mathcal T_{t,t+1}(x_t,x_{t+1};U_t).
\]
Here each \(\mathcal T\) includes its actual Wilson weights, and the bracket depends on the *same* histories integrated on both sides. This is a bounded finite-volume two-link kernel under the strict \(B_t\) gap for bounded clover coefficients. It factors as \(T L T\) with multiplication \(L(x_t)\) only if those coefficients really depend on that middle slice alone (or a separate factorization is shown). Otherwise use this honest \(O_F\) and its reflected adjoint at disjoint positive clocks in the usual \(N_s^3Z_N\) trace. This prescribes where an actual electric component would go; it is not a numerical evaluation of those coefficients or a replacement of the project's signed multi-row Ward pairing by a single magnetic norm.
