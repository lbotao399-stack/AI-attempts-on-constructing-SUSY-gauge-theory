# Positive words for the massless adjoint source

[Issue #1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655)
· standalone third supplier for [#907](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/907)
· adjoint overlap D11 · 29 December 2026 UTC. Human operator Renko6626.
OpenAI Codex. [Verification and source interface](receipt.md).

**The full external-sector inequality R8 remains open.** We obtain
three results at fixed sufficiently large physical side $d$. All
refer to the original gauge integral at exactly zero bare mass.

* **All 64 classes.** The actual words obey R8 with $Q=1$ and a
  further factor $N^{-(k+q)}$ for
  $k+q\ge C_* N^4(1+\log\beta)^{33}\beta^{-3/2}/\log N$,
  using the existing pressure estimate. A paired Gram sum removes
  the entire opposite-site multiplicity cost. See
  [P1–P3](tail.md). The threshold grows and does not resolve
  arbitrary fixed orders.
* **One physical pair.** The supremum over the actual compact
  profiles is equivalent to a weighted maximum of AP momentum
  blocks of a positive two-spin matrix. The complete polar trace
  has an exact index-restricted mass-coefficient formula at *all*
  orders. At $h=1,q=0$ we prove R8 on the common annihilator of
  $O_d((\beta/a^2)^{2/3})$ exceptional frequencies. This subspace
  can depend on the cutoff. Unweighted trace domination fails even
  after integration. Pointwise domination fails on open sets of
  strictly positive weight, without a lower rate for those sets.
  See [S1–S3 and examples](susceptibility.md) and [P §3](tail.md).
  **Neither failure refutes the integrated R8.**
* **Conditional all-order result.** The flat-character criterion in
  [transfer](transfer.md) singles out **28 nonzero rank-two classes**
  in addition to $b=0$. Under the specified H0–H2 occupied integration
  estimates, [normalization](normalization.md) and
  [moments](moments.md) give R8 at every order on the original
  untwisted fitted AP trajectory, with one generic common displacement.
  For almost every such displacement the cost is polynomial in
  $\beta$ at all sufficiently large depths at each side. Along a
  common selected subsequence the polynomial exponent can be chosen
  independently of the side, with a side-dependent prefactor.
  In those cases the corresponding nonempty ordinary excess of
  F (20)–(21) is $O_{d,t,R,\epsilon}(a^{1-\epsilon})$ at every
  fixed radius $R$ and $0<\epsilon<1$. The all-order result is **conditional**, in
  particular on the spare decay for winding records after local
  cancellations and on marked estimates on the transported charts.
  The local covariances and finite counts alone do not imply them.

## Exact prescription

Here A is `n1/research/overlap_adjoint_20261205` and F is
`n1/research/overlap_d11_nonexact_center_flux_20261226` at
main `2132234d97c878a75827fbc268fe8642d228f42d`. L denotes the
read-only sibling `low_list` at
`74586ba7cadf0ff1af43efab241b58d87b858a72`, in particular
L/words.md (R1)–(R8). File names abbreviated `occupied_X` and
`division_X` in the proofs denote A/overlap_occupied_X_dec24.md
and A/overlap_division_X_dec24.md. Mathematical $L$ in a scale
formula is the blocking factor.

Use periodic $SU(2)$ links on equal even sides $N$, $V=N^4$, all four
fermion seams antiperiodic, $\theta=0$, and the corrected law
$$
 d\mu_B=\prod_e dU_e\prod_p W_\beta((-1)^{B_p}U_p),\qquad
 W_\beta(U)= e^{\beta\operatorname{Tr}(U)/2}
                   \int f(V')f(U^{-1}V')\,dV'.
$$
This is probability Haar per link, the original radius-$1/240$ bump
and the fundamental trace as in F/anchors 3–52. Keep every supported
component. For a closed binary face field $B$ with periods $b$, set
$h=(b_{12}b_{34}-b_{13}b_{24}+b_{14}b_{23})\bmod 2$.
Use the mass-one Hermitian Wilson matrix $H$ on signed adjoint shifts,
$D=(1+\Gamma\,\mathrm{sign}H)/2$, $C=J_{\rm spin}^{-1}\Gamma$ and
$$
 p(m)=\operatorname{Pf}(C[D+m(1-D)]),\quad c_j=[m^j]p(m),\quad
 z_h=\int c_h\,d\mu_B .
$$
This is one Majorana with positive exponent and site, spin, real-color
orientation, $\operatorname{Pf}C=1$. The $m$ here is a formal parameter.
A09 and quaternionic symmetry imply $s=\dim_\mathbb C\ker D/2\equiv h$
modulo two. The coefficient $c_h$ vanishes on $s>h$. For $h=1$ the
massless vacuum itself is zero. Use $z_h>0$ after the onset of
F/anchors. Integrate the **undivided** original coefficients against
$d\mu_B/z_h$. In general no quotient by $c_h$ under
$c_h\,d\mu_B/z_h$ represents this operation.

Take the six corrected clover columns of $Y=F_{\rm clover}/g$,
$g=2/\sqrt\beta$, and six of $(YY^T)^{-1/2}Y$, set to zero at
row-rank loss in the latter case. A physical row $v^T$ is sampled
from a unit $C^1$ spin profile of fixed compact support times one of
these color columns and $a^2$. Use the common lift and tile margin
of F/sources 3–30, 44–53, 91–105. The equation rows
$a^{-1/2}v_i^TD_m$ come first and the ordinary rows $\sqrt a\,v_j^T$
second. Sources are odd on the left. Keep the prescribed equation
subtraction $\exp(-\xi^T F_e D_m C^{-1} F_e^T\xi/2)$ for the stack
$F_e$ of equation rows before $D_m$. This leaves the mixed
$\exp(\xi^T M\eta)$, $M_{ij}=v_i^TC^{-1}v_j$. In the ordinary
polynomial a selected skew-pair list $I$ of length $r$ contributes
$(-a)^r\det Q\,\det(V_{\rm selected}\bar Q_I)\prod_{j\notin I}\sigma_j$
in the skew factorization $CD=Q(\oplus\sigma_j J_2)Q^T$,
$(J_2)_{12}=1$. Group equal spectral lists before variation.
Low lists include zeros and have all heights $\le a\beta^{-1/40}$.
For the balanced odd-sector reading the coefficient of $m$ must
also differentiate the prescribed equations and correction.
No raw balanced quotient by the zero vacuum is used.

## The target and limits

For $n_\sigma$ ordinary physical rows of one chirality, take their
undilated signed partner pairs in the **centered** source order and
the complete opposite signed site sum to power $q$ divided by $q!$.
[W1–W2](moments.md) give the definitions and surviving stratum
$s_\sigma+j=k,\ s_{-\sigma}+j=q$. The target from L/words for
$p=2k$, $0^0=1$ is
$$
 I_{\sigma,k,q}=\frac{1}{z_h}\int U_{\sigma,k,q}\,d\mu_B
 \le C_d\binom{n_\sigma}{k}(Q p a)^p (Q q/a^2)^q/q!,
 \qquad Q=C(1+\beta)^C .                                             \tag{R8}
$$
The polynomial must be common across all label counts and rows.

The finite identities allow equal even sides. For the pressure input
retain $N=32\cdot3^{j+i}$, $a^{-1}=32\cdot3^j$ in the fixed-side
regime $d=aN=3^i$ of F/sources, $\beta\asymp\log N$.
For the conditional result use specifically
A/overlap_ap_target_dec25.md §1, $L=3^{k_0}$, $n_0=32\cdot3^{j_0}$,
$a=(n_0 L^J)^{-1}$, $\beta=\beta_J^A-2\kappa_{\rm collar}\asymp J$.
Here $n_s(i)=n_0 d L^s$ and $V_s=n_s(i)^4$, with $n_0$ alone denoting
the fixed reference side. The untwisted fit A supplies the bare numbers
for every class at the same $(i,J)$ and common target. There is no
twisted fit. The auxiliary choices for the conditional comparison
must precede this fit. We make no claim that a previously selected
displacement or auxiliary net satisfies all the needed hypotheses.

For the seven remaining rank-two classes the conditional bound
(W4) is **before division**. A periodic color invalidates the
flat inverse estimate used in (N2). For the 28 rank-four classes
there is no flat projective lift of the kind used here. Neutral
empty compensation also fails there. The growing window below (P2)
remains open in general, including the actual maximum in (S3).
No estimate of a scalar low-list envelope, equality of different
flux weights, volume limit, sharp reconstruction, gap or score
change follows. [#1628, final clarification](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/pull/1628#issuecomment-8190664690)
uses a positive sea mass at each regulator and the Taylor rule
evaluated with that mass. Its sharp comparison does not supply
the exact-zero external estimates here.

## Replay

With Python 3.12, SymPy 1.14.0 and an official Lean 4.19.0 or 4.32.0
binary on `PATH`, run `python3 -I -B replay.py` in this folder.
The modules import only the bundled standard library and one another.
See [receipt](receipt.md) for exact commands, pin verification,
what the formalization proves and the independent checks.
