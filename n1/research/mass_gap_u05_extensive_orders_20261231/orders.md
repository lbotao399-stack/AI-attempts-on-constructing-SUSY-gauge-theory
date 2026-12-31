# Which paths have to be tested?

Fix the physical period and use $N$ for the cutoff index. Set
$s_N=1/a_N$, $V_N=n_N^4$, $p_N=6V_N$.
All eventual bounds below refer to the original sequence of cutoffs.

## Words

Call a sequence of lengths $d_N$ thin if for every natural $m$
eventually $m d_N<V_N$. This is the form of $d_N/V_N\to0$
used in [`path_test`](PathTest.lean). For the absolute, integrated
slot word test it suffices to bound each thin path of words with
an exponent that may depend on the path. [`word_iff`](WordTest.lean)
upgrades this to one common exponent for all words. Here bounded
lengths are included.

Indeed, failure of a common exponent allows us to select a
[strictly increasing sequence](Diagonal.lean) of cutoffs at which
the exponent $b$ fails, one cutoff for each $b$. Fill intervening
cutoffs with the empty word. Every fixed extensive band has a
working exponent by [the volume estimate](volume.md). Eventually
$b$ exceeds that exponent and $s_N\ge1$, forcing the selected
failures outside the band. The resulting single path is thin and
violates every exponent.

## Ordinary bilinear moments

Put $r_N(k)=\min(p_N,2^{k+1})$. For this test we can require
**both** divergence and thinness and remove the cap. In detail,
[`MomentTest`](Diverging.lean) for the original table says

* For every $f:\mathbb N\to\mathbb N$ tending to infinity such
  that $d_N=2^{f(N)+1}$ is thin, there is a natural $b$ such that
  eventually $\Re\langle Q^{d_N}\rangle_0\le d_N!\,s_N^{b d_N}$.

The exponent can depend on $f$. No monotonicity is imposed.
The [previous sparse proof](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/307b7e31a01fbea4962fdf8c4efca77d28a284b4/n1/research/mass_gap_u05_vacuum_disk_20261230/sparse.md) supplies the
later-order comparison for ordinary moments divided by factorials.
Suppose one exponent $b$ works for all capped tests with
$b\le k\le\lfloor\log_2 p_N\rfloor$. For any $1\le j\le p_N$
choose $k=\max(b,\lfloor\log_2 j\rfloor)$. Eventually this is an
allowed index and $j\le r_N(k)\le 2^{b+1} j$. Thus
[`Late.controls`](LatePowers.lean) covers every order with exponent
$b\,2^{b+1}$. The order zero moment is one.

If no such $b$ works, select [failures](Escaping.lean) as above
with $k\ge b$. Fill the gaps with a [diverging index](Middle.lean)
of order $\log_2 n_N$. This forces divergence even off the selected
cutoffs. The extensive estimate again forces thinness. A capped
value $p_N$ cannot occur eventually on a thin path, so the
[uncapped order](SparseIndex.lean) is the one tested there.
This contradicts the path hypothesis. Conversely the uniform
dyadic estimate supplies the required bound on each such path.

[`diverging_iff`](Diverging.lean) and [`single_period`](FiniteTest.lean)
therefore recover the same tests as in the [disk argument](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/307b7e31a01fbea4962fdf8c4efca77d28a284b4/n1/research/mass_gap_u05_vacuum_disk_20261230/disk.md),
also with the [finite sign table](approximation.md).
The equivalence uses the positivity comparison for the ordinary
moments of the **original** overlap. Proving the path bound for the
interacting measure is still required.
