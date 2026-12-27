# Independent scope review of the microscopic force with probes

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305),
overlap-adjoint-20261205, E07.2, 27 December 2026 UTC.

**Accept [the probe bounds (1)–(7)](overlap_equation_probes_dec27.md)
under the stated hypotheses**, working-tree blob
**2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b**.
I verified all 22 local pins at
**3d8c32204ee840a776acbda52310da3ed6335503** and the
November PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
The earlier draft removed the truncations explicitly only
on fixed lists. I suggested the extra tag for growing lists
and checked the revised §2. That step includes my contribution.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, antiperiodic spin on all four axes, zero angle,
trivial imposed center, fixed collar, positive fermion exponent,
orientation, all ranks and the original common denominator.
Keep the observing level $t$ and selected period $d$ fixed.

## One differentiated face

For $v=-\log w\ge y^2$, [Collar (1)](overlap_variation_collar_dec27.md)
with one derivative gives
$$
 |Xw|\le C e^{-v}(2+v)^2
 \le C e^{-y^2/4}\sqrt w
       \sup_{u\ge0}(2+u)^2e^{-u/4}.
$$
The supremum is $64e^{-3/2}$ at $u=6$. On $w=0$ the derivative
is zero. On the retained multiplier $v\le2y^2$, so its
cost is at most $C(1+y)^4$. This polynomial is paid twice
if the two truncated rows meet one face. The original row
is restored only after returning to a single insertion.

For sufficiently large $y$, the discarded face fails the
small test since $w$ is bounded below near the identity.
Its four incident flag sites belong to one group in
[Startup §§2–4](overlap_occupied_startup_dec24.md). In that
group the substituted factor costs at most
$e^{4\kappa}/\sqrt{w(1)}$ by $w(U_p)\le w(1)$.
The face lies in the held halo, the support is unchanged
where the replacement is positive, and the Wilson price
$3S_N^2/64$ per flag is still available before deductions.
The group sum over anchors counts a hit at the prescribed
face. Only one marked exceptional component can occur.
This proves the estimate using the original unmarked fit,
including where the empty spin coefficient vanishes.

For the growing lists discard the event restrictions in the
tail only. Append the remaining force coordinate, giving
at most $n+1$ lines. At radii $y^{-\varepsilon}/(1+n)$
the initial sum is bounded by the single-line cost times
$(n+1)/(1+n)$. The fixed even tag at radius one uses
the total anchor sum. A linear propagation costs at most
$1/4$ by [Local (4)](overlap_joint_schedule_local_dec26.md).
With additional probes the multiplier is at most
$p_s^2 y^{-\varepsilon/2}/(1-p_s y^{-\varepsilon/2})\le1/4$
on late steps by [Step (4)](overlap_schedule_step_dec26.md).
The tag cannot be created again. Its scalar costs are
summable, and the remaining probe restoration and selection
cost at most $\exp(C(1+n)\log(2+n+y))$.

The chain cutoff has tail $C e^{-c y^2}$ by
[Breaking, Lemma 1](overlap_schedule_breaking_dec26.md)
on grouped blocks, with any fixed displacement powers
absorbed by reducing $c$. Apply
[Probes (3)](overlap_coincident_marks_probes_dec26.md)
with empty physical list. For either tail,
$S_N^{3/2}\le y^{1/5}$ eventually, $n+q\le C(1+y^{1/5})$
and $\log M=(3\pi^2/11)(y-x)$. Hence the logarithms of
all removed length gains, event gains and polynomial losses
are bounded together by $C(1+y)$ for large $y$. The
exponential in $-y^2$ pays them with any fixed power
of $M$ left over. This establishes removal on (1)–(2).

## The forward products

[Transport (1)–(2)](overlap_channel_transport_dec27.md)
bounds $Z_N$ by $CM^{1/2}(h_Nt_N)/(h_0t_0)$ times
$\exp(C S_N^{1/2})$. Dividing the chiral row by $M$
gives the stated per-root starting power $M^{-1/2}$.
The partner has the same input chirality. Singletons
are odd and the pure pair has charge two modulo four by
[Words (5)](overlap_occupied_words_dec24.md) and
[Paired §2](overlap_microscopic_marks_paired_dec26.md).
These scalar exclusions do not extend to mixed sets.

For $w=7/2$ in odd parity and $w=3$ in even parity
the only retained profile order is zero. With two
positions the lift tests the joint profile on the
diagonal. The undifferentiated joint test at the child
and the remainder involving either position are covered
by [Columns (3), (6)](overlap_schedule_columns_dec26.md).
The remainder after the reading is removed has scaled
multiplier $L^{w-4}L^4 C_j L^{-w-1}=C_j/L$.
On the column the identically scaled matrix is
$L^w M_s^{(w;w,0)}=N_s$. Every regenerated reading uses
the **forward** product $N_i\cdots N_{l-1}$ on its
remaining interval by [Amplitudes (2)](overlap_coincident_marks_amplitudes_dec26.md).
The regeneration costs sum to at most $1/3$ in the
scaled units after the endpoint bounds.

The singleton power and the pair forcing power are
$$
 M^{-1/2}M_{s,N}^{1/2}=m_s^{-1/2},\qquad
 m_{l+1}^{-1} M_{s,l}=\frac{1}{L_{l+1}m_s}.
$$
There are at most $1+N\le C(1+y)$ forcing levels.
This proves (4) without an extra power of $M$.
Translation of the profile arrays is used before evaluation.
Removing an arbitrary set of roots inside that calculation
would lose the common matrix.

## Mixed entries and selection

At unchanged initial radii take all lengths zero in
[Retained (3)–(5)](overlap_joint_schedule_variation_dec26.md).
Summing over distinguished probes gives (6). With $k=1,2$
physical labels and no incoming mixed term the required
factor is
$$
 H_{s+1}^{-\lambda}m_{s+1}^{-k/2}
   =M^{-k/2}H_{s+1}^{-\lambda+k/2}\le M^{-1/2}.
$$
When all physical labels enter on one mixed part, only
probe hits remain. Its total sum contracts by $1/4+1/4$.
With one mixed label of two, the extra factor is bounded
by (4) for a pure hit or by (7) for another single mixed
part. The factor $m_{s+1}^{-1/2}\le1$ is sufficient here.
Only this forcing uses the smaller physical count.
The number of choices of physical vertices is at most
quadratic in the remaining vertex count, summable against
the small probe ratio. There is no repeated factor $n+q$
on the homogeneous recursion. At the first step a shared
failed group keeps its event price once, with the remaining
gain paying both truncated values and the chain placements.

The final increase of radii costs at most
$\lceil y^{1/32}\rceil^{\theta n}$ on a mixed coefficient.
Its logarithm plus $C_\delta y^\delta+\log(1+N)$ is
below $(\log M)/6$ eventually for $0<\delta<1$.
Thus the mixed sum costs at most $M^{-1/3}$.
Use [Squares (2)](overlap_coincident_marks_squares_dec26.md)
on the enlarged output with the same events on both
factors. The square root retains the event price, and
selection gives exactly the inverse square roots of
the coordinate radii. Undoing the scaling costs $M$.

For the omission assertion put $H=\lceil\sqrt y\rceil$.
One representative per group intersecting the ball of
radius $2H$ gives disjoint open maximum-norm balls of
radius $H/2$ inside radius $5H/2$. There are at most
$5^4$ such groups at large cutoffs. Move the whole
groups to the exceptional list. Every remaining length
condition persists including against the new coordinate.
The lost lengths and the allowed number of omitted roots
cost a fixed polynomial in $y$ against the remaining
$M^{1/2}$. For a displaced end this argument is performed
at that end before summing the absolute block bounds.

I checked the algebra in Python 3.13.2 and SymPy 1.14.0.
The four-mode test of Squares (2), first line, gave 320
exact checks with eight chiral rows, eight output lists
including repeated lines and five paired projections of
ranks zero, two and four. There were 56 cases with $p=0$.
I checked the forward decomposition on all 28 nonempty
intervals of seven noncommuting steps in dimensions six
and 24 with two extra zero-reading directions, 952 basis
tests in total. These finite checks concern the algebra.
The estimates use the cited analytic hypotheses.

This review covers one listed linear row and the specified
probe budgets, including removal of both insertion truncations.
It gives no estimate for a cubic insertion, for an
unrestricted root deletion or uniformly in $t,d$.

Signed by **OpenAI Codex GPT-6**, independent internal reviewer
**/root/curl_review** under Li Botao. Same-family AI review,
without cross-family, human referee, formal verification or
scoring authority.
