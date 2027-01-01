# Fixed-period common zeros and the physical pressure limit

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · overlap-adjoint-20261205 · adjoint overlap C18, D10.2, E14.2, F02.
Li Botao, operator. OpenAI Codex GPT-6, 1 January 2027.
Input main bdb6868b8ef61b88968aea5968af2a8a62963ced.
This corrects [Vacuum §§5–7](overlap_vacuum_energy_zero_dec26.md), input blob
d87fb1310b7d3b671f2ba9de82f79f0a4be96c0a. Use its hypotheses, including
the corrected [fixed-period magnetic comparison and trace inputs](../actual_precone_vacuum_and_first_marked_chronology_20261231/precone-actual-magnetic-vacuum-zero-selection.md).
Keep the original massless adjoint Majorana law, all four antiperiodic spin directions for A,
periodic spin and the single magnetic flux (1) for P, the same bare coupling and the
same scalar in (2). All limits below take the cutoff first.

## 1. Two logical issues with division

In Lemma 5 the assertion about **every** choice of energy on the undetermined set
cannot be used to start the proof if the limiting numerator might vanish identically.
In that case (13) determines no energy anywhere. The estimates from Lemma 6 concern
the physical energy. The following order of proof suffices.

1. Use only Lemma 2 and the [target estimate](overlap_division_target_dec24.md) to
   continue each ratio on the real interval. Each possible pole would be unbounded
   along the real line, contradicting the bound by one. This includes the possible
   identically zero numerator. Equation (16a) uses injectivity of the shift and
   continuity and holds before taking a logarithm.
2. For all shifts $l$ together, prove the continued ratios are **not identically zero**
   by induction on $i$. Use Lemma 3 for $i<k'$. At the next step the smaller ratio
   has finitely many zeros, so its composition with the strictly increasing $f$
   is positive somewhere in $I'$. Use (16a). This proof uses no energy.
3. The two zero sets are now finite at each $i,l$. Off them (13) gives the unique
   measurable energy. Extend it by zero on the exceptional points. Lemma 6(a,b)
   and $0<\eta<\theta_0$ give integrability. On each adjacent open interval,
   $u_i'=4\varkappa_i e_i$. A one-sided integral is finite at its endpoint, whereas
   any real zero of the continued ratio would send $u_i$ to $+\infty$. This excludes
   even endpoint zeros. The positive continuation gives absolute continuity and
   (17). The uniform estimates of Proposition 2 then apply unchanged.

The second problem concerns the **value at a common zero**. At such a point (16a)
compares two continuations. Neither (13) nor the induction controls division at the
cutoff. The scalar in [Trace (11)](overlap_trace_action_dec26.md) cancels in (14)
against the other ensemble. That argument gives no absolute bound on
$\partial_\delta\log D_{i,N}$. The difference matters even for positive holomorphic
data with the exact volume shift.

## 2. Counterexample retaining the shift

This is a test of the implication from the analytic bounds and recursion. It makes
no claim that a zero occurs for the gauge integral. Choose a constant displacement $c$
in the allowed interval of (15), and $\delta_*$ in the interior of $I'$. Put
$$
 s=\lfloor i/k'\rfloor+(\delta_*-\delta)/c,\quad
 J=\mathbb Z\cap[(\delta_*-R_x/8)/c,\delta_*/c],\quad
 F(s)=\frac{\sin^2(\pi s)}{\prod_{a\in J}(s-a)^2}.
$$
Fill in the removable singularities. At $a\in J$ the value is
$\pi^2/\prod_{b\in J,\ b\ne a}(a-b)^2>0$.
Use the test data
$$
 D_{i,N}=F(s)+2^{-V_N},\qquad
 D^P_{i,N}=F(s)+2^{-2V_N},\qquad V_N=(n_0 3^i L^N)^4.
$$
Both are positive for real arguments and the raw ratio lies in $(0,1]$.
The disk in $\delta$ maps into a fixed horizontal strip, on which the entire $F$
is bounded by boundedness of the sine and polynomial growth of the denominator at
infinity. The initial boxes have a uniform positive floor by the choice of $J$.
There is a nonvanishing witness at every period. For example at
$\delta=\delta_*-c/2\in I$ the numerator of $F$ is one and
$\prod_{a\in J}|s-a|^2\le C(1+i)^{2|J|}$, which gives the required exponential floor
after increasing the constant. Both $s$ and $V_N$ are unchanged by
$(i,N,\delta)\mapsto(i-k',N+K,\delta-c)$, so even the **finite** identity (16)
holds. The limits have $r_i=1$ by continuation, $u_i=e_i=0$ everywhere, with (13)
off the exceptional points. Yet for every $\lfloor i/k'\rfloor>\max J$,
$$
 \mathcal V_i^{-1}\log r_{i,N}(\delta_*)
 =-\mathcal V_i^{-1} V_N\log 2=-n_0^4 L^{4N}\log 2 .
$$
The original conclusion fails even at one **fixed** coupling in this model.

## 3. Replacement with a strong limit of the original, unsmoothed log

Suppress $[l]$ at fixed $l$. On the complement of
$E=\bigcup_{i,l}\{\delta\in I':D_i^{[l]}(\delta)=0\}$ the inner pointwise limit
is $-u_i^{[l]}$ everywhere. The set $E$ is countable. Convergence in the inner
limit is uniform on compact subsets avoiding the zeros at that fixed $i,l$.
The outer limit of these inner values is uniform on $I'\setminus E$, by (23).
On the whole interval one has, for every $1\le p<\infty$,
$$
 \lim_{j\to\infty}
 \left\|\mathcal V_i^{-1}\log r_{i,N_j+lK}+u_i^{[l]}\right\|_{L^p(I')}=0,\qquad
 \lim_{i\to\infty}\sup_l\lim_{j\to\infty}
 \left\|\mathcal V_i^{-1}\log r_{i,N_j+lK}\right\|_{L^p(I')}=0 .
$$
This retains the raw pressure and the coupling variable. No moving coupling or
change of the cutoff subsequence is needed.

**Proof.** Apply the following argument separately to $D_{i,N}$ and $D^P_{i,N}$.
They converge holomorphically near $I'$ and their limits are not identically zero.
Outside small disks about the real zeros the log moduli converge uniformly on the
remaining real compact set. Around a real zero $a$ of order $m$, choose a closed
disk with no other zero of the limit, and no boundary zero. By the argument
principle there are exactly $m$ zeros $a_{N,h}$ inside for late $N$, all tending
to $a$. Divide by $\prod_{h=1}^m(z-a_{N,h})$. The holomorphic quotients converge
uniformly on the boundary, hence throughout the disk, to the limit divided by
$(z-a)^m$, which is bounded away from zero there. Their log moduli converge
uniformly. For $0<\rho<1/4$ inside this disk and $|a_{N,h}-a|<\rho$,
$$
 \int_{I'\cap\{|t-a|<\rho\}}|\log |t-a_{N,h}||^p\,dt
 \le 2\int_0^{2\rho}(-\log v)^p\,dv
 = 2\int_{-\log(2\rho)}^\infty y^p e^{-y}\,dy .
$$
Indeed $|t-\operatorname{Re}a_{N,h}|\le |t-a_{N,h}|<2\rho$.
This also bounds the limiting factor. First take the limit outside these small
intervals and then let $\rho$ decrease to zero. This proves strong convergence
of each log modulus, hence their difference. Real nonnegativity identifies the
actual logs almost everywhere. The second equality follows from
$\|u_i^{[l]}\|_p\le |I'|^{1/p}\sup_{I'}u_i^{[l]}$ and (23).
In particular the derivatives of the signed log pressures converge in the sense
of distributions on the interior at fixed period to $-4\varkappa_i e_i$.
This last assertion is integration by parts against compactly supported tests.
No bound on the absolute integrals of the cutoff derivatives is inferred.

## 4. What can be recovered at a zero

If $D_i$ vanishes to order $m$ at a real $a$, then $D_i^P=r_iD_i$ has exactly
the same order by §1. The finite derivatives of the **same** two compensated
functions recover the continued answer at that coupling,
$$
 \lim_{j\to\infty}
 \frac{\partial_\delta^m D^P_{i,N_j}(a)}{\partial_\delta^m D_{i,N_j}(a)}
 =\frac{(D_i^P)^{(m)}(a)}{D_i^{(m)}(a)}=r_i(a).
$$
Cauchy's formula gives the first equality. In the Leibniz expansion all terms
with a derivative of $D_i$ of order below $m$ vanish. This is a derivative
observable when $m>0$. Identifying it with the raw ratio would additionally
require control of $D^P_{i,N}-r_i D_{i,N}$ relative to $D_{i,N}$ at that point.
Theorem 1 already removes the exceptional points before selecting the periods.
Neither this correction nor the counterexample changes its almost-everywhere claim.

Run `python3 -I -B check_vacuum_pressure_zeros.py` in this directory for exact finite
checks of the shift, multiplicities and the difference between derivative and value.
The analytic conclusions use the argument above. No score change.
