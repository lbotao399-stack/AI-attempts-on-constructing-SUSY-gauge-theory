# Two-link original AP Haar conditional with genuine nonconstant Wilson weight

The one-link exact pilot has been advanced to two genuinely released noninteracting Wilson links, both with nonconstant action. The complete Majorana measure is nevertheless demonstrably nonfactorizing. This is an actually executed, certified frozen-exterior conditional; it is **not** the native midpoint H or the canonical \(T\mathcal L T\) current. No score claim.

## Original data and exact reduction

Use the same \(N_s=1,N_t=12\), mass \(m=-1/2592\), \(\beta=4\log12\), original \(11\to0\) antiperiodic seam, and oriented 144-dimensional adjoint Wilson–Majorana matrix as X3_NATIVE_SINGLE_CONDITIONAL_AP_HAAR.md. On each of ten nonflat slices use \(U_1=(63,16,0,0)/65\), \(U_2=(63,0,16,0)/65\), \(U_3=1\); slices 5 and 6 are flat. Now keep the middle link at identity and release **both** temporal links \(2\to3\), \(8\to9\), independently over their *full* original SU(2) Haar domains before applying action and Pfaffian. They are disjoint in time, their Wilson plaquette sets do not overlap, and neither is incident on the two reflected mark pairs (times \(4,7\), separation 3; times \(1,10\), separation 9). The original marks are the real curvature–gluino with true bond-reflected spin adjoint, as in the earlier pilot (color-3 clover coefficient \(2032128/17850625\)); no unverified canonical identity or padding has been assumed.

For either link \(q=(q_0,q_1,q_2,q_3)\) let \(t(q)=q_1^2+q_2^2+2q_3^2\), \(b=16/65\). A temporal plaquette for a neighboring frozen \(U=a+b\,i\) has scalar component \(a^2+b^2 R_{11}(q)\), hence deficit \(2b^2(q_2^2+q_3^2)\); the other nonflat axis gives \(2b^2(q_1^2+q_3^2)\). Thus the **actual** released plaquette action is \(2b^2\beta[t(q_L)+t(q_R)]\), with
\[
 S_W=S_{\rm ext}+\lambda(t_L+t_R),\qquad
 S_{\rm ext}/\beta=3507720/17850625,\qquad
 \lambda=2048\log(12)/4225.
\]
The true Wilson weight over these Haar links factorizes, is nonconstant in every pivot, and is retained exactly in the certified quadrature. The actual total phase is the full Pfaffian, not the positive Wilson factor.

In Gaussian-integer units \(L=21902400\), fraction-free Pfaffian elimination integrates out the common 120-dimensional hard block and retains the 24 active coordinates (two six-plus-six supports) plus source borders. Each variable temporal bond has two same-spin color triplets. Selecting its variable pairs factors into same-spin \(\mathrm{SO}(3)\) minors: size 0 or 3 gives a constant, size 1 or 2 linear in the adjoint rotation. Thus the raw denominator and the two actual marked minors have quaternion degree at most 4 **separately on each sphere**, with the other link arbitrary. There are no marked source coefficients depending on these links. The reference \(q_L=q_R=1\) is the same palindromic physical exterior as before and fixes the conventional positive orienting sign.

## Exact polynomial moments with an interval Wilson tilt

The Wilson weight is invariant under each component sign. Average the raw Pfaffian polynomial over these signs separately, and write \(s_i=q_i^2\). Its restriction is degree at most two in each simplex variable family \(s\), on \(\sum_i s_i=1\). A degree-two polynomial is determined by its four axis values and six edge midpoints:
\[
  F(s)=\sum_i F(e_i)s_i^2+
       \sum_{i<j}\{4F((e_i+e_j)/2)-F(e_i)-F(e_j)\}\,s_i s_j .
\]
Axis node \(q_i=1\) and the two sign-average representatives at each edge midpoint \(q_i=1/\sqrt2,q_j=\pm1/\sqrt2\) have **rational adjoint entries**. Excluding overall sign duplications gives 16 Pf evaluations per link and \(16^2=256\) full signed raw polynomial evaluations via the hard reduction.

Write \(e^{-\lambda t}=e^{-2\lambda}e^{\lambda(2s_0+s_1+s_2)}\). The latter positive series is integrated to degree 36 in each link with exact Dirichlet moments of \(s\sim\mathrm{Dirichlet}(1/2,\dots,1/2)\), namely \(\mathbb E\prod_i s_i^{m_i}=\prod_i(2m_i-1)!!/[2^{\sum m_i}(\sum m_i+1)!]\). The absolute scalar tail is bounded by \(4^{37}\,38/(37!\,34)\) since \(0<2\lambda<4\); for \(s_i s_j\) multiply this by its actual unweighted moment, and for the extra \(t\) insertion by at most 2 more. The code encloses \(\log12=3\log2+\log(3/2)\) with 64 atanh terms and geometric tails, and explicitly encloses the overall \(e^{-4\lambda}\) for the true physical tilted raw integrals. All noninteger arithmetic is directed 55-decimal fixed-point BigInt interval arithmetic; the final divisions are made only after certifying the positive exact conditional raw denominator. Original signed polynomial coefficients, including possible negative observations, are not changed into positive coefficients. The positive exponential expansion just bounds the true Wilson weight.

## Executed certified enclosures

Relative complete raw physical conditional partition, compared with the same fixed exterior at \(q_L=q_R=1\) (so \(e^{-S_{\rm ext}}\) and the fixed \(L^{-72}\) cancel):
\[
 [0.034854733621648917691779,\quad0.034854733621648917691832].
\]

| Genuine reflected local separation | Actual signed conditional covariance interval | Both pivots set to identity, diagnostic |
|---:|---|---:|
| 3 | [0.002798016766504949256844, 0.002798016766504949256853] | 0.003037051310188364509191… |
| 9 | [0.000716287247378829050366, 0.000716287247378829050369] | 0.000736251055911975326508… |

For the actual two released plaquette-deficit sums \(U_i=512\,t_i/4225\), the exactly same original signed normalization gives
\[
 \operatorname{Cov}(U_L,U_R)\in
 [0.000123899348607378245829,\quad0.000123899348607378245932].
\]
The dimensionless \(\operatorname{Cov}(t_L,t_R)\) interval is [0.008436892737329793165087, 0.008436892737329793172034]. This is a direct native experimental rejection of the assumption that releasing two disjoint Wilson links makes them independent under the full Majorana conditional. Under the Wilson weight alone the covariance would vanish identically. We do not assume that the pointwise Pfaffian is positive on the whole released product, and this is a signed conditional covariance, not a Gibbs concentration estimate.

## What remains to measure actual H

These are two links of **one** AP history, so reusing them as conditionally independent endpoint replicas in \(H=P\mathsf B^2P\) would be invalid, as the measured covariance concretely demonstrates. For native H, the two histories must be sampled or integrated separately from the actual positive \(\|\mathcal K\|_{\rm HS}^2\) boundary bridge conditional on one **retained spatial** boundary field or a declared cell, with its true thermal marginal. The present active temporal holonomies are not spatial retained-cell coordinates. The first tractable next calculation is one or two released spatial boundary links on the \(N_s=1\) torus with a genuine gauge-invariant trace/clover occupation cell and the true nonconstant Wilson tilt, then compare raw \(M_a,R_{ab}\) against a canonical reflected \(TWT\) transfer mapping before using those numbers as \(H_F\) inputs. The current odd clocks are genuinely bond-reflected local Euclidean marks, not a claim about that canonical padding or even-clock Ward observable.

Exact replay source with both plaquette insertions: check_X3_native_two_link_wilson_AP_haar_plaquette.mjs (the basic raw/covariance runner without extra plaquette moments is check_X3_native_two_link_wilson_AP_haar.mjs). Below are machine-readable interval endpoints in the 55-decimal BigInt normalization before common \(e^{-S_{\rm ext}}\) and \(L\) powers.

```json
{
  "plaquetteT": [
    [
      "0.677684013162469881143196",
      "0.677684013162469881146228"
    ],
    [
      "0.677684013162469881143196",
      "0.677684013162469881146228"
    ],
    [
      "0.467692514433320444285100",
      "0.467692514433320444287939"
    ]
  ],
  "plaquetteTcov": [
    "0.008436892737329793165087",
    "0.008436892737329793172034"
  ],
  "actionCov": [
    "0.000123899348607378245829",
    "0.000123899348607378245932"
  ],
  "evaluations": 256,
  "lambda": [
    "1.204518063613212931443892",
    "1.204518063613212931443893"
  ],
  "den": [
    "0.034854733621648917691779",
    "0.034854733621648917691832"
  ],
  "cov": [
    [
      "0.002798016766504949256844",
      "0.002798016766504949256853"
    ],
    [
      "0.000716287247378829050366",
      "0.000716287247378829050369"
    ]
  ],
  "rawTilted": [
    [
      "348547336216489176917796517619885747409292235099382176",
      "348547336216489176918315120906486930276561195600659774"
    ],
    [
      "3435778105238571892769062633938560665440744067",
      "3435778105238571892774081752314650831314450321"
    ],
    [
      "879553000205880775752090043363396531175216362",
      "879553000205880775753415124920674665341080751"
    ]
  ],
  "referencePf": "476219421262203974058880461039175625017555813117213042118845564525858265326176274030114106843100236442992334025916959413826525745164719828725398373358280990555113932760013321028602236807582277033739360039599919129309334364407306279470733443611482642462969821382752371566199416245720559154074397637470620987624312093830239634657247142571124278313298949562653548193595588310349668871565070047227512223120951926045504420312662006646051111867353823399332103095751791271610944000000000000000000000000000000000000000000000000000000000000000000",
  "relativeRawNumerators": [
    [
      "0.000000000343577810523857",
      "0.000000000343577810523858"
    ],
    [
      "0.000000000087955300020588",
      "0.000000000087955300020589"
    ]
  ],
  "refCov": [
    [
      "0.003037051310188364509191",
      "0.003037051310188364509192"
    ],
    [
      "0.000736251055911975326508",
      "0.000736251055911975326509"
    ]
  ]
}
```

Independent Wilson-weight check: `check_X3_native_two_link_AP_alternating_tilt.mjs` directly encloses the unshifted alternating Taylor series for `exp(-lambda*t)`, with even-degree 36 and a negative omitted tail bounded by its first magnitude (ratios decreasing there). It avoids the positive shifted exponent and the common exponential restoration. Its independently obtained denominator, both reflected marks, and cross-plaquette covariance intervals contain the four primary intervals, checked by exact decimal-integer comparisons.

Separate root replay completed both primary and alternative full signed same-history Haar tilts (exit 0). No retained-boundary or ambient positivity comparison is inferred.