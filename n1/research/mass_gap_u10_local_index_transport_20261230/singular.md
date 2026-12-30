# Pure insertions on the entire fine history

The use of the charged scalar here is different from a
bound on a fixed projection of the massless ket. It
controls the **undivided positive coefficients**, even
on the part missed by every one of a prescribed finite
list of observers. This is a written consequence of
[the disk](disk.md) and [the probe bound](sectors.md)
under their hypotheses, at fixed physical period.
We also give the leading asymptotic of the normalized
positive-mass index pressure.

## 1. Pure scalar and the original kernel stratum

Suppress $N$ on $a=a_N$, $\beta=\beta_N$ and $\nu=\nu_N$.
Use $d\mu$ for the original gauge weight with Haar measure
and the actual normalized auxiliary kernels. In this
notation the Pfaffian is **not** included in $d\mu$.
Put $Z_0=\int p_0\,d\mu>0$. At fixed admitted bare $U$
write $h_\pm$ for the complex ranks of the two chiral
parts of $\ker D$, so $\nu=h_+-h_-$. Put
$$
 p_*(U)=\prod_{0<c<1}
             (c^2)^{\operatorname{rank}_{\mathbb C} E_c/4}
$$
on all ranks, using the whole original height spaces.
By [Source §1 (2)](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/mass_gap_d01_vanishing_sea_mass_20261229/source.md)
and [the signed mass identity](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/mass_gap_u13_axial_imbalance_20261230/original.md)
the ordered empty polynomial at this field is
$$
 p_U[ax,ay]=(ax)^{h_+/2}(ay)^{h_-/2}
 \prod_{0<c<1}
     [c^2+a^2xy(1-c^2)]^{\operatorname{rank}_{\mathbb C}E_c/4}.
                                                               \tag{50}
$$
Indeed take $m=a\sqrt{xy}$ and $z=\tfrac12\log(x/y)$
on the positive quadrant with $m<1$. The factor
$e^{z\nu/2}$ converts the two powers of $\sqrt{xy}$.
The exponents are integers by the chiral pair and
conjugate-pair structure. Polynomial uniqueness gives
(50), including on the axes. In particular (50) has no
inverse at a height zero.

Use $P_N$ of [Sectors §4](sectors.md) and for
$\sigma=+,-$ write $c_{k,\sigma}$ for its pure
coefficient of $x^{2k}$ or $y^{2k}$ respectively.
Using the admitted divisibility $\nu\in4\mathbb Z$,
we obtain for $k\ge1$
$$
 \begin{aligned}
 \mathcal S_{k,\sigma}
    &=\{\nu=\sigma\,4k,\ \dim_{\mathbb C}\ker D=4k\},\\
 c_{k,\sigma}
    &=\frac{a^{2k}}{Z_0}
      \int_{\mathcal S_{k,\sigma}}p_*\,d\mu\ \ge0 .
 \end{aligned}                                               \tag{51}
$$
No division by the zero-mass vacuum of a singular
configuration occurs. The equality uses all physical
histories in the stratum, with no test of a presumed
coarse or repaired index. Extra zero modes of opposite
chirality contribute only to **mixed** coefficients.

From (45) and the absolute sum for
$Q_N=e^{-b_{11}xy}P_N$, whose pure coefficients are
unchanged, there are $c_0,C>0$ such that at $r=c_0/\beta$
$$
 \sum_{\sigma=\pm}\sum_{k\ge1} c_{k,\sigma}r^{2k}\le C.
                                                               \tag{52}
$$
Consequently the entire minimal-kernel part has a
summable positive bound. In particular
$$
 \frac{\rho_N^2 a_N^2}{Z_0}
 \int_{|\nu|=4,\ \dim_{\mathbb C}\ker D=4} p_*\,d\mu
       \le C'(\beta_N\rho_N)^2 .                              \tag{53}
$$
This is the normalization and rate asked for in
[the charged quadratic test](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/post100_actual_physical_source29_20261230/U10/u10-actual-charged-quadratic-phase-pressure-zero-kernel-sector-source-dec30.md).
It includes the exceptional part of
[the trace test](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/post100_actual_physical_source29_20261230/U10/u10-actual-index4-zero-mode-trace-observer-phase-derivative-source-dec30.md).
For a retained quaternionic row map $B$ with operator
norm bounded by $b$, the two paired squared singular
values in [the volume formula](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/post100_actual_physical_source29_20261230/U10/u10-actual-index4-zero-mode-paired-observer-volume-formula-dec30.md)
have product at most $b^4$. Thus (53) can be multiplied
by that upper bound when paying for the observed
volume. It does not require any lower singular value
of $B$ on the kernel. In particular a vanishing observed
volume does not remove the unobserved contribution.

## 2. Location-dependent signs and exceptional sets

For each chirality $\sigma$, expand the original
$U_m$ of Source §1 only on that sign. For a subset
$S$ of the complete signed microscopic lines of that
sign let $P_U(S)$ be its unscaled ordered complete
reading. All these coefficients are nonnegative by
[Source §3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/77716e5691abaab7f3819a5102a703f2797b8aa9/n1/research/mass_gap_d01_vanishing_sea_mass_20261229/source.md),
including on singular strata. Their sum at size $2k$
is $p_*1_{\mathcal S_{k,\sigma}}$ by (50).
Every odd size has sum zero and therefore has every
term zero. This uses positivity **before** the
integration over the fine field.

For any measurable multipliers $f_S$ on the full
physical history with $|f_S|\le1$, termwise positivity
gives the absolute bound
$$
 \frac1{Z_0}\sum_{\sigma=\pm}\sum_{k\ge k_0}
    (a z)^{2k}
    \!\!\sum_{\substack{S\text{ of sign }\sigma\\ |S|=2k}}
    \int |f_S|\,P_U(S)\,d\mu
 \le C(z/r)^{2k_0},\quad k_0\ge1,\quad 0\le z\le r .          \tag{54}
$$
Thus a **bounded test after extraction** can select
locations or singular histories without an analyticity
assertion for the test. No such test was inserted into
the proof of the disk estimate. The domination concerns
the pure positive readings in (54), not arbitrary open
letters or a subset with both signs.

For example consider phase factors
$e^{i\theta\sigma f(\ell)}$ at the microscopic lines
with bounded real $f$. At degree two the first-order
mass coefficient vanishes already on each line.
Hence the charged contribution to the coefficient
of $\rho^2$ in the negative second phase derivative
of the log of the partition is exactly the sum of the
positive two-line coefficients with factors
$(f(\ell_1)+f(\ell_2))^2$. It lies between zero
and $4\|f\|_\infty^2(c_{1,+}+c_{1,-})$, uniformly
over such profiles. This bounds the physical charged
quadratic by $O(\|f\|_\infty^2(\beta\rho)^2)$ after
restoring $\rho^2$. The neutral two-line term has a
difference of the two profiles and needs a separate
spatial estimate.

## 3. Leading term with cutoff-uniform remainder

For $m=a\rho$ put $v=\rho/r$, eventually $0<v\le1/2$.
Reduce $c_0$ if necessary so that
$\sum_{i,j}|q_{ij}| r^{i+j}\le C$ for
$q_{ij}=[x^iy^j]Q_N$, and $1/|Q_N(\rho,\rho)|\le C$.
Since $q_{00}=1$ and there is no term of total
degree one, $Q_N(\rho,\rho)=1+O(v^2)$ uniformly.
For $k\ge1$ the coefficient of $e^{2ik\theta}$ in
the characteristic function at $z=i\theta$ is
$$
 \pi_m(\nu=4k)=
 \frac{\rho^{2k}\sum_{j\ge0}q_{2k+j,j}\rho^{2j}}
      {Q_N(\rho,\rho)} .                                     \tag{55}
$$
The factor removed in forming $Q_N$ cancels exactly
on this circle. For the negative sign interchange
the two indices on $q$. Removing the $j=0$ term in the
numerator costs at most $C v^{2k+2}$. The denominator
correction on that leading term has the same bound.
Thus simultaneously
$$
 \big|\pi_m(\nu=\sigma\,4k)-\rho^{2k}c_{k,\sigma}\big|
           \le C' v^{2k+2}.                                   \tag{56}
$$
Multiplying by $16k^2$ and summing is justified by the
common geometric bound for $v\le1/2$. The contribution
of all $k\ge2$, including their leading terms, is
$O(v^4)$. With (51) this gives
$$
 \begin{aligned}
 \mathbb E_{\pi_m}\nu^2
      &=16\rho^2(c_{1,+}+c_{1,-})+O((\beta\rho)^4),\\
 \frac{a^2}{2m^2}\mathbb E_{\pi_m}\nu^2
      &=8(c_{1,+}+c_{1,-})+O(\beta^4\rho^2).
 \end{aligned}                                               \tag{57}
$$
Here the error in the second line is $o(\beta^2)$
under the physical smallness condition. These are
**absolute**, not relative, errors when the leading
coefficient tends to zero.

The same coefficient argument has a measured version.
Retain the gauge history from a fixed allowed lower
level down, with the subsequent probability draws.
In $P_N$ keep its pushforward instead of taking its
total. After compensation by the **same** mixed scalar
the resulting coefficients have the bound used above
with their total variations in place of absolute values.
Indeed [Disk §3](disk.md) gives the bounded variation
series after compensating all the emitted scalars.
Restore the two pure quadratics by (45) and the
higher scalar by (49). The exponential of a series
of bounded absolute norm has bounded absolute norm
on this smaller disk. This multiplication preserves
the stated variation estimate. Integration over finer
fields is still **inside** the variation norm.

In (55) use these measure coefficients in the numerator
and the same scalar denominator. The signed mass identity
holds at every initial field and the normalized kernels
are unchanged. The Fourier coefficient is therefore the
actual subprobability of the sector on the retained
history. Its leading measure is exactly $\rho^{2k}$
times the pushforward of the positive measure in (51).
The proof of (56) gives the same error **in total
variation** on those fixed retained data. We do not
assert this variation bound on finer observed data or
a convergence rate after dividing by a vanishing
sector probability. The fine-history domination (54)
is a different statement restricted to the undivided
pure coefficients.
