# Energy growth and sign from the same current readings

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · adjoint overlap D01.2, E14.2, U1.U05, U1.U18 and U1.U19.
Li Botao, operator. OpenAI Codex GPT-6 /root, author, 30 December 2026 UTC.
[Input](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/8eb01a966bf70d4c14bf6e44dd1cac36980b9ac9) · [Proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/25bdfc56a1e254da141857c2b1087b638b6cf374) · [Internal AI review](REVIEW.md).

## 1. Ward comparison

For the magnetic and ordinary mass-zero integrals $P,A$ at a common bare coupling $\beta$, [differentiation](RawDerivative.lean) of the weighted plaquette deficits gives

$$
\partial_\beta\log(P/A)=\operatorname{mean}_A-\operatorname{mean}_P .
$$

Let the physical volume be $V$, the limiting ratio $r>0$, and $e$ the energy in [EndpointMoments](../EndpointMoments/README.md). Under the [trace comparison](TraceLimit.lean) the weighted trace difference tends to $4Vre$. For the Ward coefficient $a$ and ordinary flux limit $m$, the weighted flux difference tends to $-rm$, giving $m=-ae$. The [absolute bound](CellWard.lean) uses the ordinary flux estimate directly and needs no separate limit for that reading. Time coordinate zero is lattice axis three.

## 2. Reflection and sign

The four positive-time weights $4,-6,4,-1$ at $h,2h,3h,4h$ have moments $1,0,0,0,-24$ for powers zero through four in units of $h$. The single pulse minus evaluation at zero is the negative fourth forward difference. For fourth derivative bounded by $C$, the [reflected error](PulseRemainder.lean) is bounded by

$$
(4+6+4+1)Ch^4+Ch^4=16Ch^4 .
$$

[Choose](CurrentSpacing.lean) $u=3^{\lfloor(i-2)/5\rfloor}$ at period $3^i$ with $i\ge7$. Then $u\ge2$, $4u^5\le3^i$. Put $h=u^{-4}$ and take spatial radius $u^5$. The two scale factors are

$$
(u^5)^3 h^4=u^{-1},\qquad (u^5)^{-2}h^{-9/4}=u^{-1}.
$$

First take the cutoff limit for the reflected square of the current, summing the two spins. The signed flux uses the spin average. With the [spatial integral](SpaceKernel.lean) $\operatorname{spatialPrice}=\int_{\mathbb R^3}(1+\|z\|)^{-5}\,dz$ and $1\le Ba$, [the resulting bound](CurrentSign.lean) is

$$
-e\le\frac{B}{u}
\left(225(C^2\operatorname{spatialPrice}+8C)+16C^2\right).
$$

The constants must be uniform at each fixed deficit ceiling before increasing the period.

## 3. Filled cells and calibration

At resolution $q$ the [cell](SmallMesh.lean) has side $\ell=1/(2\cdot3^q)$. There are $2\cdot3^{i+q}$ cells per axis. At cutoff $N\ge q$ each cell spans $16\cdot3^{j+lN-q}$ lattice steps. [Translation](CellShift.lean) uses the original word evaluation. The derivative lies between radii $\ell/8$ and $\ell/4$ while the unit mass lies inside $\ell/16$. The [support margin](CellSupport.lean) is at least $\ell/16$.

The [reflection bound](CellSelected.lean) requires the two-word tests and undivided full-grid numerators on the given sequence. [Division](CellVacuum.lean) charges one physical vacuum over all cells. At deficit $H$ with $H+M\ge0$ the resulting factor per cell is $\exp((H+M+1)\ell^4)$. The tests cost $b^2$ and the current coefficients $4C^2$.

For the two mixing coefficients $s,t$ the [ordered probe](BilinearScale.lean) reads
$\operatorname{Re}(\bar s s A+\bar s t P+\bar t s Q+\bar t t R)$, with $A,P,Q,R$ now the four ordered probe entries. The [finite tests](FiniteCalibration.lean) include $|\operatorname{Re}A-16z|\le z$ and $|Z-z|\le z/4$ at $z>0$. With their detector, cross and residual bounds and the positive wave factor $w$,

$$
a\ge 8w|s|^2,\qquad a\ge6w(|s|^2+|t|^2).
$$

For scale ratio $L=3^l\ge3$ the [transfer](ChargeTransfer.lean) uses the full squared Frobenius norm of the two-by-two matrix. With $L^7\|M_j\|_F^2\le4$, the stated spacing, gluino and curvature conditions, and $u_j=L^4 M_j u_{j+1}$, the [induction](CurrentLevels.lean) gives

$$
1\le G w_0\|u_0\|^2\le G(L^2)^n w_n\|u_n\|^2\le G(L^2)^n a/6.
$$

Choose the first depth with $(L^2)^n>T\exp((H+M+1)\ell^4)$. For the [same current](CurrentSample.lean),

$$
|e|\le GL^2T\,4C^2b^2(K+1)\exp(2(H+M+1)\ell^4).
$$

[Arbitrarily fine cells](CurrentGrowth.lean) give $2\ell^4\le\eta$ for each $\eta>0$. The costs are fixed before periods, couplings and cutoff subsequences.

## 4. Scope and evidence

[StationaryData.current_choice](CurrentChoice.lean) retains the fitted corrections, original history, offsets, holomorphy, finite lower bounds on $\operatorname{Re}W$, disk and both vacuum mesh tests. [currentMeasurements](CurrentBalance.lean) implies both energy estimates. The bilinear labels are generic, individual current rows may be empty and the scale chain is linked at its terminal probe. Identifying the physical supercurrent and actual running matrices, proving the reflection and derivative estimates, the filled-grid bounds and the Ward comparisons remain open. No unconditional statement or grade is claimed.

[Vacuum energy §§4, 6](../../overlap_vacuum_energy_zero_dec26.md) · [Sign §§4, 5](../../overlap_vacuum_energy_sign_dec25.md) · [source roster](sources.tsv).

From the repository root use full Git history and the [parent toolchain](../README.md) with Lean 4.19.0.

~~~sh
p=n1/research/overlap_adjoint_20261205/SelectedSector/CurrentBalance
python3 -I -B -W error "$p/verify.py" --sources-only
python3 -I -B -u -W error "$p/verify.py" --out /new/private/CurrentBalance
~~~

The author rebuilt 58 local and seven additional dependency modules at the [proof revision](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/25bdfc56a1e254da141857c2b1087b638b6cf374) using Lean 4.19.0, `-j1 --trust=0 -DwarningAsError=true`. The private EndpointMoments stage supplied 2,552 source-checked dependencies. All 224 individual and joint reports agree, SHA-256 `a54456b55795821b3a4f6bb3fff9c55cad44817f66e96904816446d06b1981e8`. Kernel driver `6765ac1f2d316b7002b24f79f37db16be12adf5cb58fd63b0ad14f1b1327a371` checked 2,618 project modules including the joint import, 10,562 with libraries and 76,945 constants. It accepted the 224 roots and the historical conditional `GoT.gapOfTheory : GoT.Stmt.Root` with `propext`, `Classical.choice` and `Quot.sound`.
