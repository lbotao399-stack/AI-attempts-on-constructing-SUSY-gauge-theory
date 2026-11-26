# Gaussian holonomies and the complete terminal energy interface

**24 November 2026. Human operator:** Li Botao. **AI author:** ChatGPT
GPT-6 Astra Pro, source agent. **Task:** stage45-energy-rough-20261124.
**Live task:** [Issue 91](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/91),
child of Issue 72. **Route:** Wilson–Majorana. **Input:**
8316bf4e302d1e3c734f433907e174c983628666, tree
14cf174860b37f6849d2dcc1cd18ddabf35d5ee9.

The packet proves the accumulated flat-holonomy bound for the actual
eliminated Gaussian factors and an energy-weighted estimate for the
complete terminal polynomial. It preserves the exact scalar vacuum,
the physical terminal Pfaffian at its zeros, every retained degree,
all original source labels, and every contact term.

## Proved scalar contribution

[gaussian_holonomy_factor.md](gaussian_holonomy_factor.md) uses the
actual frozen centered Hessian and the actual lifted Majorana operator.
Complete Hessian/path blocks, complete finite powers and exact long
remainders are covariant; their closed traces are invariant.
On a flat field the exact stationary mean is its staircase.

A trace atom can depend on a flat holonomy only if its complete
support winds around the torus. The existing full coefficient budget
therefore gives, for fixed terminal periods \(N_\mu\),
\(V=\prod_\mu N_\mu\), and \(N_{\min}=\min_\mu N_\mu\),
\[
\left|\log
 \frac{\text{accumulated flat Gaussian factor}}
      {\text{its exact identity-background value}}\right|
\le
\frac{29160V}{(a_{\mathrm{ext}}N_{\min})^5}
\left[\frac12L_{H,\mathrm{all}}
     +C_{\mathrm{mean}}L_{\mathrm{Pf},\mathrm{all}}\right].
\]
The exact sum is bounded using
\[
\sum_{\ell\ge0}3^{4\ell}
      e^{-a_{\mathrm{ext}}3^\ell N_{\min}}
\le\frac{180}{(a_{\mathrm{ext}}N_{\min})^5}.
\]
The identity-background value is retained multiplicatively, together
with the full \(k(g_j)V_{j+1}\) normalization at every level.
Only a ratio formed from the same physical density cancels it.

The constants and the positive coarse coefficient radius are the
unchanged ones from the all-depth reference proof. They are fixed
before volume and depth; the displayed final bound depends on
terminal geometry. The eliminated masses obey the existing reference
condition \(|m_j|\le1/(8M_f)\), \(M_f=4374\pi^2\). This does not
establish membership of an interacting critical trajectory.

## Complete terminal estimate

[complete_terminal_energy_bound.md](complete_terminal_energy_bound.md)
uses the actual positive reference and its proved global lower/local
upper scalar comparison. Its original terminal quantities are
\(n=6V\), \(d=9V+3\), \(S\ge aE\), and the positive constants \(s,z\).
For \(0\le\kappa<a/2\),
\[
\mathbb E_{S,g}
 [(E/g^2)^\alpha e^{\kappa E/g^2}]
\le s^{-d}
 \left[\frac{\alpha}{e(a/2-\kappa)}\right]^\alpha
\qquad(\alpha>0).
\]
At \(\alpha=0\), the right side is \(s^{-d}\).
This is one terminal volume factor, not a local rough charge.

The complete exterior estimate uses \(h=M^{-1/2}\) and all the
original source weights. If the actual polynomial has the complete
envelope
\[
\|P\|_{h,\eta}\le
 e^{\kappa E/g^2}\sum_\alpha B_\alpha(E/g^2)^\alpha ,
\]
then complementary Pfaffians give
\[
\frac{\|\text{complete source integral of }P\|_\eta}
     {Z_{\mathrm{ref},f}}
\le
\frac{e^{2K}M^n}{z\,s^d}
\sum_\alpha B_\alpha
 \left[\frac{\alpha}{e(a/2-\kappa)}\right]^\alpha .
\]
The zeroth term means \(B_0\). The optional real scalar \(f\) requires
the actual bound \(|f(U)|\le K\) on the whole compact field space.
For the existing positive reference, \(f=K=0\).
Its denominator obeys
\(Z_{\mathrm{ref},f}\ge e^{-K}zZ_g\) when \(g\le e^{-4K}g_*\).
The physical terminal mass interval remains
\(|m|\le1/(54N_0^2)\).

The source weights are not changed. All commuting marks must be
included in the polynomial before taking the estimate; the positive
law is held fixed. The complete radius-\(H\) version, \(H\ge2\),
and the original positive last kernel width give the unchanged C10
density bound (22). The exact pointwise contact translation determines
any required enlargement to \(H\); an integrated functional bound
does not supply it automatically.

## Exact finite controls

Run from the repository root:

~~~sh
python3 -I -B n1/research/stage45_energy_rough_20261124/sources/verify_gaussian_holonomy.py --check
~~~

The initial run passed and wrote
[gaussian_holonomy_certificate.json](gaussian_holonomy_certificate.json).
The standard-library
[verifier](verify_gaussian_holonomy.py) uses integers and rational
arithmetic, with no floating-point evaluation.

| Finite calculation | Exact scope |
|---|---:|
| Complete covariant cycle kernels | 18 cases, with 36, 48, or 60 coordinates |
| Endpoint covariance entries | 43,200 |
| Positive-gap Gram entries | 43,200 |
| Closed-trace coefficients | 180 |
| Full determinant evaluations | 36 |
| Directed four-dimensional words | 149,796 |
| Nonzero-winding words | 3,668 |
| Exact finite geometric sums | 65 |
| Positive-series and finite lacunary controls | 208 each |
| Signed bounded-multiplier cases | 12,320 |
| Energy-moment derivative sign checks | 90 |

The cycle kernels retain the complete four-spinor times three-color
tensor. They are finite controls for the trace construction, not an
additional physical four-dimensional Wilson computation.
The 12,320 scalar controls include 6,600 cases with a negative scalar
value and 6,600 with a zero scalar value. The analytic source theorem
uses the already proved complete complementary-Pfaffian estimate;
the program does not claim a new finite physical source certificate.

## Remaining gate and attribution

The first missing physical estimate is the actual whole-domain
coefficient-energy bound for the complete generated terminal remainder,
including its off-flat Gaussian part, at the prescribed source radii.
It must meet the empty-source condition (14) and the full radius-\(H\)
budget in (22). The flat theorem does not imply a whole-domain bound
for \(f\), and no new field map is used to claim one.

The nonlinear compact history integration and the actual critical-mass
trajectory remain separate requirements. No C14/C15 status or score is
changed. The scientific assertions here are authored by the source
agent; the packet's separately attributed review supplies independent
AI scope review, not external human refereeing or formal verification.

