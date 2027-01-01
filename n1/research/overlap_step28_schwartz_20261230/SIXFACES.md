# A quantitative joint law for the six forward faces

[Guide](README.md) · [Single loops](THERMALFIELD.md) · [Pressure](BULK.md) · [Chiral application](CHIRALSCALE.md) · [Verification](VERIFY.md)

Fix an article cutoff. Work with the [normalized massless vacuum](BULK.md),
$V=N^4$, $N\ge2$, and sufficiently large $\beta$. At any fine site $y$
let $X=(P_p)_{p\in I}$ be the six forward plaquettes of side one based
there, with $I=\{(i,j):i<j\}$. Write $dg$ for probability Haar measure,
$d(g,h)=\|g-h\|_{\rm op}$, and

\[
 k(g)=\exp(-\beta d(g,1)^2/2),\qquad
 \gamma=\int k(g)\,dg,\qquad d\nu_\beta=k(g)\,dg/\gamma.
\]

For fixed $R\ge0$ impose $\log\beta\le RV$. Constants below are uniform
in the period, coupling and site. No index hypothesis enters.

* For **every** continuous real $f$ on $SU(2)^6$,
  \[
    \mathbb E_0 f(X)\le \log\int \exp(f)\,d\nu_\beta^{\otimes6}+C.
  \]
  [`variational`](ChargeLimit/JointLaw/EndPoint.lean) uses the
  [normalized integral](ChargeLimit/JointLaw/Reference.lean) on
  the right. This is a bound in the continuous-test formulation
  of relative entropy. It leaves room for correlations of order one
  in thermal units.
* With $F_b(g)=\operatorname{tr}(\sigma_b g)/(2\mathrm i)$, every
  continuous predictor $T$ of $F(P_p)$ from the other five group
  elements satisfies
  \[
      \beta\,\mathbb E_0\|F(P_p)-T(X_{\ne p})\|_2^2\ge l>0 .
  \]
  See [`expense` and `prediction`](ChargeLimit/JointLaw/Prediction.lean).
  The test, chosen face and predictor may vary with the parameters.
  The statement uses the full physical expectation. It asserts no
  pointwise lower bound after conditioning the physical law.

## Refreshing one face while retaining the other five

For fixed $A\ge0$, suppose $W\ge0$ is continuous on the six group factors,
and for a chosen $p$ satisfies

\[
  M_p W(X):=\int W(X[p\leftarrow g])\,dg\le A\beta^{-3/2}
\]
for every setting of the remaining factors. Without the growth
restriction on $\beta$,
[`conditional`](ChargeLimit/JointLaw/Conditional.lean) gives

\[
   \mathbb E_0\log(1+W(X))\le K_A+12\log\beta/V.
\]

The essential change from the [single-loop proof](THERMALFIELD.md)
is geometric. Varying a link of the marked square could change another
face based at the same site. To avoid this, permute the axes so that
$p=(\sigma 0,\sigma i)$ and reflect the zeroth axis. On links the
[reflection](ChargeLimit/JointLaw/Mirror.lean) reads a reversed link
at the shifted base for the axial component. This
[preserves product Haar](ChargeLimit/JointLaw/Measure.lean).
The reflection acts only in the comparison integral. For the physical
law we use the already proved even translations.

Write $w=2x$ for the marked bases with $x_0+1<N$ in representatives,
and $U$ for the links in the new frame. The physical six-tuples at the
translated sites agree [exactly](ChargeLimit/JointLaw/Offset.lean)
with the six-tuples in this frame. The selected component now reads
$U(w,0)^{-1}Q_{w,i}U(w,0)$, for the [bulk pivot](BULK.md)
$Q_{w,i}$. Multiplying $U(w,i)$ on the left by a fresh Haar variable
[refreshes this one component](ChargeLimit/JointLaw/Refresh.lean).
The other two axial planes use different transverse links. The three
transverse planes lie one slice ahead. In the bulk ordering break
ties by giving direction $i$ [priority](ChargeLimit/JointLaw/Priority.lean).
[`Aligned.fixed`](ChargeLimit/JointLaw/Fixed.lean) also protects a
previously retained six-tuple from changes at another pivot.

Put $\tau=A\beta^{-3/2}$. Pad $W$ by $\tau-M_pW$ so that its one-face
integral is exactly $\tau$. Add the padded test to $k(Q_e)$ on marked
pivots and the constant $\tau$ on all other pivots. The Haar integral
of the product is [exactly](ChargeLimit/JointLaw/Product.lean)
$(\gamma+\tau)^{3(16V-1)}$. The Wilson comparison and the lower
[pressure bound](BULK.md) give a log cost of order $V+6\log\beta$.
There are at least $V/2$ marks. The normalized physical expectation
of the log is identical at each mark, giving the stated estimate.

## Two uses of the conditional test

For positive continuous $H$, use $W=\gamma H/M_pH$. Each application
of the estimate replaces $H$ by its Haar average in one argument
at a cost $K_A+12\log\beta/V-\log\gamma$. The
[six steps telescope](ChargeLimit/JointLaw/Chain.lean). Taking
$H=\exp(f)\prod_p k(P_p)$ cancels the Haar normalization costs
against $\gamma^6$. The remaining expected quadratic term is bounded
by the [single-face second moments](THERMALFIELD.md).

For the predictor use $L_v(g)=\|F(g)-v\|_2^2$ and take

\[
 W(X)=\chi(P_p)\exp\{3t-4\beta e^{2t}L_{T(X_{\ne p})}(P_p)\},\qquad t\ge0 ,
\]
where $\chi(g)=\min(1,\max(0,2-4d(g,1)))$ equals one on the physical
support. On $d(g,1)\le1/2$ the scalar coordinate $1-d(g,1)^2/2$
is $1/2$-Lipschitz. The [Pauli identity](ChargeLimit/JointLaw/Coordinates.lean)
and a [minimizer](ChargeLimit/JointLaw/Cap.lean) $h$ of $L_v$ on this
cap give $d(g,h)^2\le8L_v(g)$. This yields a
[Haar budget](ChargeLimit/JointLaw/Bump.lean) uniform even in $v$ and $t$.
Taking $t=K_A+12R+2$ gives the strictly positive lower bound $e^{-2t}$.
The minimizer is used separately for each fixed $v$. No continuity of
a selected minimizer is needed.
