# The magnetic Wilson sign and the original ordered coefficients

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
adjoint overlap, U14–U16. Li Botao, operator. OpenAI Codex GPT-6
/root, calculation and formalization, 28 December 2026 UTC.
Input [99ecea6e](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/99ecea6e408823e980c67cb95b7ef365a24b5ebb).
[Lean sources and replay](MagneticFine/README.md).

## 1. Admitted periodic sign

Use the magnetic period P and the original A parameters of
[Pair §§1–2](../mass_gap_20261227/gap_twisted_pair_dec27.md).
The spin multiplier in [fineShift](MagneticSource/BareWilson.lean)
is one. Use the magnetic seam on its link argument. For a nonzero
gauge density, each lifted fundamental square has chord less than
$1/120$. Conversion to the periodic plaquette multiplies the lift
by a central sign. In the adjoint action this sign occurs twice.
Hence for every forward square
$$
 \left\|\operatorname{Ad}(\mathrm{plaquette})-1\right\|
 \le 3\left\|1-\mathrm{coverSquare}\right\|<1/40 .
$$
[FineFlux](MagneticFine/FineFlux.lean) and
[FineFrame](MagneticFine/FineFrame.lean) give the unitary shifts
and the switch estimate in this frame.

For the Hermitian Wilson kernel $H$ of `fineKernel`, the frame
identity has positive Gram term of norm at most $48$ and remainder
of norm at most $30/40$. Thus
$$
 \tfrac14\,1\le H^2\le \tfrac{199}{4}\,1,\qquad
 \left\|1-H^2/256\right\|\le 1023/1024 .
$$
The scalar power series on the spectrum gives the actual sign
([FineGap](MagneticFine/FineGap.lean)). The magnetic overlap $D$
and occupied projection $F$ therefore satisfy
$$
 D=\tfrac12(1+\mathrm{chir}\,\operatorname{sign}H),\qquad
 F=\tfrac12(1+\operatorname{sign}H),\qquad
 F-P_-=\mathrm{chir}\,D,\qquad J_{\rm slot}(F-P_-)=-CD ,
$$
where $P_-$ is the negative chirality projection, $C$ is the charge
matrix and $J_{\rm slot}$ is the linear slot matrix in
[FineDonor](MagneticFine/FineDonor.lean). The spectral exclusion
here is for the Wilson kernel. $D$ can have a kernel.

## 2. Signs of the undivided words

Take even side $n$. In the prescribed packed order the top
coefficient of the Gaussian is one. The filled ket $V$ with this
top coefficient satisfies, for every row $z$ and exterior argument $u$,
$$
 V(\mathrm{remove}(z,u))=V(\mathrm{raw}(zCD,u)).
$$
Subtract the Gaussian with matrix $CD$. Its difference from $V$ has
the same removal rule and zero top coefficient. Descending by degree
gives zero, including when the Pfaffian vanishes. The pairing
[FineInner](MagneticFine/FineInner.lean) takes the vacuum, birth
and removal rules to the Fock inner product without a sector-dependent
rescaling.

For an ordered list $z$ of $k$ rows the exact
[formulas](MagneticFine/FineCoefficient.lean) are
$$
\begin{aligned}
 \mathrm{orderedWord}(CD,z)
 &=i^k\langle\mathrm{plusKet},\mathrm{fineWord}(\mathrm{fineColumn},z)
       \,\mathrm{fineKet}\rangle ,\\
 \mathrm{jointRead}(0,z,\mathrm{gaussian}(CD),\mathrm{gaussian}(-C))
 &=i^k\langle\mathrm{plusKet},\mathrm{fineWord}(X,z)
       \,\mathrm{fineKet}\rangle .
\end{aligned}
$$
Here $X$ is the centered letter. Multiplication by the contact
factor cancels the auxiliary factor and leaves the tilted Gaussian,
with factor $(-i)^k$ on the blade. For the rows at spins $0,1$ of one
site and color, $X$ acts by the creations in order $1,0$ with one
minus sign. Anticommutation gives the order $0,1$. Each single mass
has the other minus sign of [BareMass](MagneticSource/BareMass.lean).
Two masses give sign $+1$ and $i^4=1$.

For every configuration the gauge-weighted Pfaffian equals
`b.vac.density` and the centered two-source density equals the
gauge weight times the bare pair at the original source weight
`b.mass`. At zero gauge weight both equalities hold by multiplication
by zero. [FineLaw](MagneticFine/FineLaw.lean) and
[FineQuotient](MagneticFine/FineQuotient.lean) integrate these identities
before division. [FineStage](MagneticFine/FineStage.lean) retains all
the [ordered-limit hypotheses](overlap_magnetic_test_dec28.md).

## 3. Comparison on the original spacing

Use width index zero, hence one fine cell, in the Fourier symbol
of [NativeGrid](NativeGrid/README.md). The alias set consists of zero
alone. With $p$ in the centered cube, $W$ the scalar Wilson part
and $\omega$ its positive radial energy,
$$
 \omega^2=W^2+\sum_{\substack{\mu\in\{0,1,2,3\}\\\mathrm{axes}}}\sin^2p_\mu ,
 \qquad
 \frac1{1+\sum_{\substack{\mu\in\{0,1,2,3\}\\\mathrm{axes}}}
       \sin^2p_\mu/(\omega+W)^2}
 =\frac{\omega+W}{2\omega}\quad (p\ne0).
$$
At zero the graph formula is evaluated separately. $W=-1$ and
$\omega=1$ give zero overlap. The two symbols $W_\pm$ of
[WilsonSpin](MagneticFine/WilsonSpin.lean) are $W$ plus or minus
$i$ times the real slash of the sine vector. The shifts in the
positive symbol have coefficients $(-1+\gamma_\mu)/2$ forward
and $(-1-\gamma_\mu)/2$ backward, with constant term $3$.
Then $W_-W_+=\omega^2 1$ and $D(p)=(1+W_+/\omega)/2$.

The power $j$ of $1-W_-W_+/256$ has Fourier support in radius
$2j$. Left multiplication by $W_+$ adds at most one to the radius.
Since $1\le\omega^2\le53$, the scalar power is bounded by
$(255/256)^j$. For radius $r=2j+1$, summing the Fourier coefficient
norms with the squared weight $(1+|z|_1)^2$ costs at most
$$
 \mathrm{layerPrice}(j)=(2r+1)^4(1+r)^2
       (1+\mathrm{wilsonSize})(255/256)^j .
$$
[WilsonWindow](MagneticFine/WilsonWindow.lean) and
[WilsonTails](MagneticFine/WilsonTails.lean) justify interchanging
the sign series and the full winding sum.

Let $\delta\ge0$ bound the chord of every oriented elementary loop
in the lifted color operator. Write $e_j$ for the operator norm of
the difference of the true slack power and the ordered transport
of the symbol power. Concatenation moves a hop through the ordered
path by plaquette exchanges. The two-hop estimate gives
$$
 e_0=0,\qquad e_{j+1}\le(1023/1024)e_j+
   \mathrm{doubleCost}\,\delta\,\mathrm{layerPrice}(j).
$$
Summing the finite recurrence and keeping the last error nonnegative gives
$$
 \sum_{\substack{j\ge0\\\mathrm{powers}}} e_j
 \le 1024\,\mathrm{doubleCost}\,\delta
     \sum_{\substack{j\ge0\\\mathrm{powers}}}\mathrm{layerPrice}(j).
$$
The extra left hop costs at most
$\mathrm{hopCost}(+)(e_j+2\delta\,\mathrm{layerPrice}(j))$.
Multiplication by $1/16$ from the inverse square root and $1/2$
from the overlap gives $1/32$. The last change of path costs
$2\,\mathrm{secondMoment}\,\delta$. Thus for every field $v$,
$$
 \|Dv-\mathrm{word}(0,\mathrm{seam}(A),v)\|
 \le \bigl(\mathrm{seriesCost}/32+2\,\mathrm{secondMoment}\bigr)
                      \delta\|v\|.
$$
See [WilsonSum](MagneticFine/WilsonSum.lean),
[WilsonPolar](MagneticFine/WilsonPolar.lean) and
[WilsonAction](MagneticFine/WilsonAction.lean). With $\delta=D_0/n^2$
for a nonnegative loop bound $D_0$, [fineBand](MagneticFine/WilsonBand.lean)
uses this exact occupied projection and $C_0=0$. Its matrix row bound
is finite at each cutoff. It supplies no interacting terminal expansion
or uniform physical mass threshold.
