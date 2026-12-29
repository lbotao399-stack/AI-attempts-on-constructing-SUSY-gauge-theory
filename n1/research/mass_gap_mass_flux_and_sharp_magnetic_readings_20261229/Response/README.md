# Finite displacement on the original grid

[The mathematical supplement](SHARP.md) gives an exact scalar equation
for the finite gap and sharp endpoints using the measured response and
the abstract complementary test. Given $m>0$ on a ready Band, the
ratio of upper to lower gap endpoints is below $1.00000136$ by
[the unrounded spectral estimate](SHARP.md#L121). The following estimates
use the actual magnetic setting. In each line the number bounded
is $n\gamma/\epsilon$ for **both** gaps of the same final graph.

| Inputs in addition to a ready grid, a Band and patch membership | Written bound |
|---|---|
| The original per-column response error $\epsilon/32$, in particular at `pairDelay` | $[0.67469,0.73953]$ |
| The response error $\epsilon/20000$ used on the fine tail | $[0.70589,0.70833]$ |
| A further finite tail for each fixed selection and comparison bound | $[0.7071046,0.7071095]$ |

The first two lines use exact sampling of the original zero residues.
The third uses the fact that the first variation of the transported word
changes the colour sector. These are written estimates. The reported
Lean declarations in 78 have the original constants.

## Comparison on the common patch

Use the public revision `efbafbcb5022c49b38caa9f1a00ebfb419678dd5`.
The controlling score entries are U14 and U17, lines 85 and 88.
The proof maps and all source slices are pinned in [SOURCES.tsv](SOURCES.tsv).
Use the [main calculation](../78/PROOF.md), [the kernel computation](../../mass_gap_physical_pair_slots_and_boundary_spectra_20261229/26/PROOF.md) and [the two-column estimate](../../mass_gap_physical_pair_slots_and_boundary_spectra_20261229/Band/README.md).

The [paired theorem](../XuGap/Sprint78PairedBand.lean#L15),
[original grid window](../XuGap/Sprint78Calibration.lean#L65)
and [small-shift tail](../XuGap/Sprint78PairedBand.lean#L37)
all return the [same bracket](../XuGap/Sprint78GapInterval.lean#L18).
The [companion statement](../XuGap/Sprint78OriginalGrid.lean#L37)
adds the exact kernel and Gram conclusions.

**Operator and signs.** In the one auxiliary periodic box, let $P$ be
physical plus, $Q=I-P$, and $F$ the orthogonal projector onto the final
occupied graph. The letters used for projectors here do not denote the
two physical spin structures. The native convention takes the complement
of the positive sign projection and reverses native chirality.
`band_graph`, `literal_dirac` and `band_binding` give, in half-overlap units,
$$
 D_F=(2P-I)(F-Q)=PF+Q(I-F),\qquad
 D_F^*D_F=D_FD_F^*=PFP+Q(I-F)Q .
$$
Thus $Z=P\cap F^\perp$ and $M=Q\cap F$ give the orthogonal kernel
$Z\oplus M$. The index is $\dim Z-\dim M=4$. The two gaps here are the
minimum ratios of $I-F$ on $Q$ and $D_F$ on $Z^\perp$. These minima
coincide. For a positive opposite floor use the adjoint transfer of 26,
then restrict back to $Q\subset Z^\perp$. If $M\ne0$ both are zero.
Only after excluding $M$ is $Z^\perp$ the complement of the whole kernel.

**Input separation.** Fix a positive grid side $n$, a selection $s$,
a comparison bound $B$ and frequency $K$ with `ready s B n K`. Take
$d:\mathrm{Band}\ U\ B$ with $U$ in the open linkwise $n^{-4}$ patch
of the shifted reference at $\epsilon=s.\epsilon$. In `BandCount` lines
82–90, comparison to the unshifted word
gives the trial dimensions, the two low tests $t/n$, both complementary
floors $1/(6n)$ and the index. Here $A=\mathrm{trialPlus}$ has dimension
six, $W=\mathrm{trialMinus}$ has dimension two, and $t=(1+DC)\epsilon$.
The shifted word at the *same width* enters through `band_moved` at
$|2B+D|/n^2$. The patched Band supplies the comparison and charge
transport. No final gap enters `original_tests`. The compressed implication
`responseBound` suffices for the $1/64$ coefficient of 26. The two-plane
control in the two-column estimate has ratio $1/16$ and mixed response at least
$1/32$ in units $\epsilon/n$, so no coefficient above $1/16$ follows
from those abstract tests alone. The control is algebraic.

**Pairing.** The physical conversion is
$(-iv_0,iv_3,-v_1,v_2)$. The neutral columns in physical slots are hence
$-e_2,e_3$ times the common real neutral colour and sample weight.
With the site minus sign in `gridJ_apply`, $Jw_1=w_0$ and $Jw_0=-w_1$.
The columns are orthonormal. The antiunitary squares to $-I$ and
preserves $P,W$ and the range of $H+C_0$ by the Band transport identity.
Consequently it preserves $F$, $H_r=F\cap W^\perp$ and
$L=P\ominus PH_r$. The projector product $LF$ intertwines $J$.
The images of the pair are orthogonal with equal norms, even in the
zero case. Thus $m=n\|LFw_1\|$ controls every unit vector in $W$.
This is why 78 can use one column's error without a $\sqrt2$ factor.

**Projection and constants.** The first reader carries negative charge,
the second positive charge. In the latter response the unused lower
colour has the same spin as the positive reader. It is orthogonal to
all six trial columns by colour or spin, including the other residue.
Its norm equals the reader norm $v$. This verifies the full projection
in 78 §5. The diagonal and crossed entries alone would not suffice.
The original signal is $i\epsilon V_1/(\sqrt2 n)$, where $V_1$ is
the sample of `neutralResponse 1`. Its reader component is
$R_1=A V_1$, and $\|V_1\|=\sqrt2 v$. Write
$\delta=n\|D_Fw_1-i\epsilon V_1/(\sqrt2 n)\|$.
Testing with $R_1/v$ and using 26's mixed correction gives
$m\ge\epsilon v/\sqrt2-\delta-6t^2$. The two-column argument in the two-column estimate
pays $\sqrt2\epsilon/32$ for a superposition. Its $29/48$
intermediate floor and $3/5$ final floor are valid. Already
$\sqrt{11/24}-\sqrt2/32<0.64$ before any other loss, so the
triangle inequality used there cannot certify $0.64$ from these budgets.
The paired diagonal argument of 78 gives $\sqrt{11/24}-3/64>0.63$ by
$\epsilon/64-6t^2\ge3t\epsilon/16$.

The low test makes $F|_W$ injective. Since $F=FW\oplus H_r$
orthogonally and $P|_{H_r}$ has floor $1/(6n)$ by adjoint transfer
from $Q\ominus W$, the index gives $\dim L=6$. For $p\in A$, lift
$(I-L)p=Pu$ through $P|_{H_r}$. Then
$\|(I-L)p\|^2=|\langle u,Fp\rangle|\le6t\|(I-L)p\|\|p\|$.
Equal ranks give $\|A-L\|\le6t$. Applying this only to the signal gives
$$
 |m-\epsilon v/\sqrt2|\le\delta+6t\epsilon v.
$$
For the lower endpoint of the bracket use the price in 26 with
$g=m/(1+18t^2)$ in units $1/n$. Then
$g^2(1+36t^2-36g^2)\le m^2$. For the upper endpoint choose
$y=Fw_1-u$ with $u\in H_r$ cancelling the regular plus component.
The summands are orthogonal, $\|y\|\ge\sqrt{1-(t/n)^2}$ and $\|Py\|=m/n$.
Thus $Qy\ne0$. Cauchy–Schwarz applied to
$\|Qy\|^2=\langle FQy,y\rangle$ gives its opposite norm ratio at most
$\|Py\|/\|y\|$. Hence
$$
  m/(1+18t^2)\le n\gamma\le m/(1-t^2)
$$
including $m=0$, where the lower bound follows directly from nonnegativity.
That zero case is a diagnostic for the abstract estimates. The compressed
source response on a ready Band already excludes it.

With $v^2\ge11/12$, $\delta\le\epsilon/32$ and $t\le1/1024$ the
lower estimate is valid because
$$
 (0.7071-6/1024)\,0.9574-1/32>0.64(1+18/1024^2).
$$
`frozen_pair` supplies the bracket. The count and surviving Gram at
this delay come separately from `original_band`. On the fine tail,
$1-r\le v\le1+r$ and $\delta\le r\epsilon$. The error in $n\gamma/\epsilon$
is at most $6t+2r+18t^2$. At $r=1/20000$ this gives the two advertised
endpoints even using $0.7071<1/\sqrt2<0.7072$.


## Thresholds

For the last assertion, $18t^2\le t$ and $7t+2r\le\rho$.
The thresholds exist by `preferred_gram`, `response_taylor` and
`band_moved`. The comparison term in the relative error is divided by
$n\epsilon$. For the powers of three choose $l\ge j$ and $3^l$ above
the extra threshold, together with the `original_sizes` cutoff.
Scaling $\epsilon$ down with fixed $C,D$ preserves `smallShift` since
its left side is quadratic. The profile controls in `Selection` are
independent of that shift. This changes the reference and can change the
delay. Existence of the corresponding Bands is a separate question.
