# Comparing the intensive pressure with the free Pfaffian

[Guide](README.md) · [Limiting integral](FREEENERGY.md) · [Bulk pressure](BULK.md) · [Pointwise argument](GAUGECHOICE.md) · [Mass comparison](MASS.md) · [Verification](VERIFY.md)

Fix any article cutoff $c$. Write $V=N^4$, $Z_W$ for the pure Wilson
partition, $p_m(U)$ for the oriented massive Pfaffian at coarse field
$U$ divided by the article's reference Pfaffian, and

\[
 Z_m=\int w_\beta(W)\,p_m(\operatorname{fermionLinks}(W))\,dW,\qquad
 \rho_N(m)=p_m(1).
\]

These are the [original finite integrals](ChargeLimit/MassDensity.lean)
with all four antiperiodic cuts, including $Z_1=Z_W$ and the physical
massless $Z_0$. The mass in $p_m$ enters through $D_m=mI+(1-m)D$.
No factor has been raised to a fractional power in the gauge measure.

## Bounds

Define the intensive error and two scales

\[
 e_N(\beta,m)=\frac{\log Z_m-\log Z_W-\log\rho_N(m)}{V},\qquad
 h=N^{-1}+\beta^{-1/3},\qquad T(m)=2+4|\log m|.
\]

There are $\beta_0\ge1$ and $K>0$ depending only on the cutoff
such that for every positive integer period and every $\beta\ge\beta_0$,

\[
 \begin{aligned}
 e_N(\beta,m)&\le Kh &&(0\le m\le1),\\
 e_N(\beta,m)&\ge -T(m)Kh &&(0<m\le1).
 \end{aligned}
\]

See [`comparison` and `Comparison.bound`](ChargeLimit/FlatPressure/Uniform.lean)
and the [definition and positivity checks](ChargeLimit/FlatPressure/Excess.lean).
The two estimates therefore hold with one set of constants across the
mass window. The constants have been chosen for a symbolic bound and
are very large.

In particular $e_N$ tends to zero as $N,\beta\to\infty$ for every
fixed positive comparison mass in the interval. The same holds for
positive moving masses when $T(m)h\to0$. This includes $m=N^{-p}$ for
any fixed $p>0$ if $(\log N)^3/\beta\to0$. The upper bound works for
arbitrary masses in the closed interval, also when $\beta$ increases
faster than every exponential of $V$. See the [filter limits](ChargeLimit/FlatPressure/Limit.lean).

For the physical denominator the upper estimate means

\[
 \frac1V\log(Z_W/Z_0)\ \ge\ -\frac1V\log\rho_N(0)-Kh .
\]

An equality up to $o(1)$ at $m=0$ would require the missing reverse
inequality. The two bounds at positive mass cannot be specialized to
zero by continuity with an error uniform in volume. Nor does an
$o(V)$ bound on a log ratio give the order-one control of a ratio
required in the [optimized majorant](MASS.md).

## Integration without a small-field assumption

For the original fine action $S$ put
$Q=(2K_{\rm bulk}+72\log2)V+6\log\beta$, $X=\beta S/2-Q$.
By [the exponential moment](ChargeLimit/Bulk/Moment.lean),

\[
    \int e^X w_\beta\,dW\le Z_0\le Z_W .
\]

The [configuration-wise bound](GAUGECHOICE.md) costs
$C_L(S)=10^{21}(120V/L+960 L^2 S)$ at any integer length
$1\le L\le N$. On the support of $w_\beta$,

\[
  p_m/\rho_N(m)\le e^{C_L(S)},\qquad
  p_m/\rho_N(m)\ge e^{-T(m) C_L(S)}\quad(m>0).
\]

Write $C_L(S)=C_L(2Q/\beta)+uX$ with
$u=1920\cdot10^{21} L^2/\beta$. If $0\le u\le1$,
convexity gives $e^{uX}\le 1-u+ue^X$. For $r\le0$ the two tangent
inequalities at zero give $1-r+re^X\le e^{rX}$. Integrate the
first with $u$ and the second with $r=-T(m)u$. In the second
inequality the affine function of $e^X$ can have either sign,
and the negative coefficient reverses the moment comparison.
This proves the [finite inequalities](ChargeLimit/FlatPressure/Partition.lean)
with $Kh$ replaced by $C_L(2Q/\beta)/V$. The lower bound for this
choice does not require $u\le1$.

Finally let $L=\lfloor\min(N,\beta^{1/3})\rfloor$. For sufficiently
large $\beta$ this meets the slope constraint. The log remainder obeys
$\log\beta\le 4V\beta/L^3$ by splitting off $3\log L$ and using
$L\le V$, $\beta/L^3\ge1$. Thus
[$C_L(2Q/\beta)\le K'V/L$](ChargeLimit/FlatPressure/Rate.lean)
and [$1/L\le 2h$](ChargeLimit/FlatPressure/Optimize.lean).
All steps are independent of the mod-four index condition.
