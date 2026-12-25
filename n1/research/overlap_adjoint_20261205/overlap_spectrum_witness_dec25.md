# One common continuum extraction including the separated interaction test

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D05 at D04.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Use [probe (1)–(4)](overlap_spectrum_probe_dec25.md),
blob **d9fcbd04b690074e25b9bf22aed17d3d929b0c4f**, and
[margin (1)–(5)](overlap_spectrum_margin_dec25.md),
blob **0a41a5374786c6c27e6ff1e46e4547043abb2e9c**,
through **7012cd9f195226e881fab8ac8dd96c2899da9946**.
We enlarge [the fixed-period limit §§1–5](overlap_spectrum_limits_dec25.md),
blob **2f19428dc3e6a3ba6589a983ed6b1277fa321221**,
at its own chosen real coupling and cutoff sequence.

## 1. The retained functional at a fixed scale

Use any fixed physical side $d=3^i$ and fixed $s$.
Allow all the invariant color powers (2) of probe
on that lattice, with one joint coefficient at each
chosen root. Use the common history, also for
overlapping supports. Allow their linear combinations
and call one such coefficient functional $\Lambda$
on the level-$s$ ket. It has a finite operator norm
independent of $N$, for example at most $2^{6V_s}$
for the sum of any subset of the patterns with
multipliers of modulus at most one, by counting
complete lines. At the disjoint roots of probe §2
this is precisely the product of the local physical
observables on the microscopic fields.
The empty functional is the plus bra.

Keep the current and pair lists of
[continuation (2)](overlap_division_continuation_dec25.md),
blob **bd2785fc5830c219a381d9bb9764159d89393331**.
For a choice of birth $s<t\le N$, insert their
ordered exponential at $t$ with its actual inverse
matrices, quadratic corrections and scalar
subtractions. Apply the centered substitutions
through $s$, including every wave. Read $\Lambda$
there and divide after integration by the original
vacuum. Denote the resulting functional by
$F_t^\Lambda$ with $N,d,s$ understood. For the
empty functional this is exactly $F_t$ by
[chain (2)–(4)](overlap_occupied_chain_dec24.md),
blob **c9c0d637e7553f0a75746d932f12cff6a0d4211e**.
The same formulas show that the additional slots are
tested on $B_s$ in the very same original centered
polynomial as the others. We use the joint centered
prescription also on overlapping tests. With no
current or pair labels $F_t^\Lambda$ is independent
of $t$.

There is a finite $C_{d,s,B}$, independent of $t,N$,
for the physical box $B$ and admitted small radii
of scalar §3 such that
$$
 \begin{aligned}
    \|F_N^\Lambda\|_{\rm phys}
      +\|F_t^\Lambda\|_{\rm phys}&\le C_{d,s,B}\|\Lambda\|,\\
    \|F_N^\Lambda-F_t^\Lambda\|_{\rm phys}
      &\le C_{d,s,B}\|\Lambda\| L^{-(t-1-s)/20}.                    \tag{1}
 \end{aligned}
$$
Use the cutoff onsets at the chosen period in
[target (2)–(4)](overlap_division_target_dec24.md).
Here is the fixed-level argument, including the
subtractions that have not yet passed through
the integration.

Stop [scalar §4](overlap_division_scalar_dec24.md),
blob **ada8435b94c8e452577f8dfbb943ba1707e3d01c**,
at $s$. The exact scalar beyond $u_s$ is
$$
 \sum_{\substack{s\le j<t\\\mathrm{performed\ steps}}}
                (W_j-W_j^{\rm loc})
  -\sum_{\substack{0\le j<s\\\mathrm{pending\ steps}}}
                W_j^{\rm loc}.                                     \tag{2}
$$
Each $W_j$ uses its own birth. The first sum costs
at most $C_B r^2$ by scalar (5). For the second,
[birth §3](overlap_division_birth_dec25.md)
bounds the absolute cost at $j$ by $C(r+r^2)V_j$
using the full degree-one term, the Taylor terms
through total order three and the spare cover
and radius weights. This sum is finite at fixed $s$.
The marked arrays remaining at $s$ have sum of
absolute operator costs at most $C r V_s$ by
continuation (2). Bound the whole density in
Hilbert norm by the absolute series of the log
and the disjoint packing, as in scalar (7) with
the $V_s$ roots. Use [first boxes (1)](overlap_division_small_dec24.md)
for its unmarked part. Then apply $\Lambda$ and
target (3) for division. This proves the first
bound of (1).

For $t<N$ put $\omega_j=L^{-(t-1-j)/20}$ for $j<t$.
For $j=s$, [matching (3),(7),(9)](overlap_division_matching_dec25.md),
blob **061511da4e56bdaf8803377ff2c4d9539ff4e5ce**,
give the marked differences with factor $\omega_s$.
Use the absolute series with one distinguished
difference in the log or the packing as in matching
§4. In the first sum of (2), the proof of matching
(11) with its absolute sums restricted to $j\ge s$
gives at most $C_B r^2 L^{-(t-1)/20}$ including
the extra microscopic steps. In the pending sum
apply matching (10) at each $j<s$ to degrees at
least two. For degree one use the linear scalar map
on the difference in matching (3) at $j+1\le s$.
All profile subtractions are linear in those scalar
records with the same centers. The preceding estimate
of the pending terms therefore gives a difference
bounded by $C_{d,s,B}\omega_s$, since
$\omega_j,\omega_{j+1}\le\omega_s$ there.
Telescoping the scalar exponentials now proves
the second bound. At $t=N$ the difference is zero.

## 2. The mixed physical measurements

Use $t=\lfloor(\log_L\log x_N)/8\rfloor>s$ eventually.
Run the joint experiment of limits §1. At $t$ replace
its final bra by the substitution from $t$ through
$s$ followed by $\Lambda$. On each draw the
coefficient operator norm of this additional
reading is at most $\|\Lambda\|$ because
[variation §3](overlap_division_variation_dec24.md)
gives norm at most one for every exterior power
of the intervening column. Consequently [birth (2)](overlap_division_birth_dec25.md)
becomes $\|\Lambda\|\exp(CV_t)$ by its same
operator proof, now before the last pairing.
On adding ordinary and equation variables use
[combined (4)](overlap_division_combined_dec25.md),
blob **6fbfd53078d21ae581c696f773d0260f59936f66**.
Each removed contact involving a level-$t$ slot
passes to the corresponding contact involving
$B_s$ by substitution, since $B_{s,t}B_t=B_s$.
This retains all mixed noise and ordinary contacts
of the original observations. The new root factors
are even, so moving them together across a word
gives no additional sign.

More explicitly, the error of [angles (1)](overlap_spectrum_angles_dec25.md),
blob **adbbd09d7f19999bfd1356b3c84a31726c380523**,
with its leading current functional replaced by
$F_N^\Lambda$, is at most
$$
         C_{d,s,B}\|\Lambda\|
          \left(x_N^{-1/100}+L^{-(t-1-s)/20}\right) .               \tag{3}
$$
For the first term apply that proof up to the
replacement of the signed mass. The following
are the uses of the retained functional in it.

* Combined (5) and contacts (2) estimate a
  Hilbert-valued difference before the reading.
  The bound of birth above multiplies this by
  the additional constant $\|\Lambda\|$.
  The short gauge means in angles §1 use the
  variation of the **same unobserved** level-$t$
  vector before that operator, so their errors
  have the same multiplier.
* The signed measure in angles (2) is invariant.
  The new substitution is equivariant on rotating
  the full history and (2) of probe is invariant.
  The lower-tree rotations and all rounded endpoint
  conditioning of angles §§2–3 therefore apply.
  At the selected microscopic bonds in [Fourier (3),(6)](overlap_division_fourier_dec25.md),
  blob **09baae0e88e4283b77593fab9511b444aa374ec3**,
  the new operators after level $t$ depend only on
  the retained links and additional conditional
  choices. Their conditional average at fixed
  retained data is a bounded row on the vector
  in that estimate. No recalculated microscopic
  argument enters this row. The signed mass in
  angles (3) is now exactly $F_t^\Lambda$.
* The Haar multiplier bound in angles §3 is unchanged.
  Apply (1) to replace the signed mass by $F_N^\Lambda$.
  This gives the second term of (3).

This proves (3) at fixed $s$ without claiming any
mixed bound uniform in the observing level.

## 3. Selection and the strict difference

Within the sequence of limits §4 take the countable
diagonal there also over every $s$, all periods and
all the finite root patterns at that scale. For
each pattern and degree $b$ the first estimate of
(1) gives the bound
$$
  C_{d,s,B}\|\Lambda\|(8b/r)^b
                   \prod_{j=1}^b\|f_j\|_{C^4}
$$
on the coefficient with $b\ge1$ profiles, by
homogeneity. At degree zero use (1) itself.
The countable Fourier tests, telescoping in
the profiles and the absolutely convergent
Fourier expansion of the joint tests in limits
§§4–5 thus give a common limit for all these
coefficients. Equation (3) passes the mixed
tests to that same sequence, retaining the
original limiting contact and path factors
with the new limiting functional in place of
$F_d$. At interior radii use the degree tail
in limits §4 with the fixed extra constant.
For a finite family of observing scales one
can take linear combinations of these tests.
The argument requires one common observing
scale within each added product of root powers.

Apply this selection on the unit torus at the
one fixed $s$ of margin §2. By finiteness of the
list in probe (3), margin (5) survives unchanged:
$$
 \boxed{\displaystyle
  \lim_{N\ {\rm selected}}\mathcal W_N
       \ \ge\ \tfrac12(c_1\rho^3)^{4V}e^{-2BV}(c_K/3)^{12V}
       \ >\ 0
       \ =\ \mathcal W_{\rm Wick}.}                                \tag{4}
$$
In (4) $B$ is the action bound of margin §3.
If the number of patterns is $m$, one fixed
product has limit at least the positive constant
in (4) divided by $m$. No cutoff-dependent choice
of a largest product is needed. All products
were prescribed before extraction and each has
two or more disjoint physical supports. Formula
(4) is a violation of the full matched elementary
Wick rule, at fixed physical smearing and coupling,
in the unconditioned massless theory. It supplies
a fixed-period witness. It gives neither uniqueness
under changing the subsequence nor preservation of
the margin in the four-space limit of D11.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
