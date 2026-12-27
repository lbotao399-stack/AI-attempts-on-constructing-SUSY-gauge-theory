# The direct cubic term vanishes on the measured cells

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E07.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 27 December 2026 UTC.
Input main **b08e9fc95c559b3cebf4e21390c6cc5df74c95af**.

Use the selected massless SU(2) adjoint Majorana half-overlap,
periodic gauge, four antiperiodic spin axes, fixed smooth collar,
trivial imposed center and zero angle. Keep the positive exponent,
fixed orientation, all saturations and original single denominator.
Use the hypotheses of the cited adjoint estimates, including those of
[November](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.

* [Modulus (1)–(3)](overlap_absolute_modulus_dec27.md)
  **64b90e0074fa9b9a9a95203aedb9696c237441f2**.
* [Hits (1)–(7)](overlap_equation_hits_dec27.md)
  **aaa6602a288cf37a07038f4ee8e9718a9e2f71b0**.
* [Cells (1)–(4)](overlap_equation_cells_dec27.md)
  **af4875a1a1c794cbd60fcc41e5de0e926ca04fb3**.
* [Gauge (1), (7)](overlap_equation_gauge_dec27.md)
  **232e958729f7372077482b5c6c944956b7b68348**.
* [Application (1)–(13)](overlap_equation_application_dec27.md)
  **dec450381688d2fd4f7a8bd12cf6a28cea29098d**.
* [Force §§1–2](overlap_equation_probes_dec27.md)
  **2a14b6a39709291d7d5ad7706f4b17b7ab90ba9b**.
* [Rotation §2](overlap_occupied_rotation_dec24.md)
  **9b74dea22bc3b6cf0aa8807c834afbf127780494**.
* [Breaking Lemma 1](overlap_schedule_breaking_dec26.md)
  **0992360b2935d173f30409d694a615f25f76e188**.
* [Surface §1](overlap_equation_surface_dec27.md)
  **dec8a4358d5bcbaa4e84778b59b14ddf8fda793e**.
* [Retained (1), (7)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Hybrid §4](overlap_original_current_hybrid_dec27.md)
  **447ccfffabbbf4103f96167ce1f398de064e2c30**.
* [Products (3)–(12)](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.
* [Supercurrent (9)–(9a)](overlap_supercurrent_separated_dec25.md)
  **c7243f773b7215c5e43a3654569860108ad099b8**.


## 1. A uniform bound before projecting the triple

Use the hypotheses, common trajectory
and order of limits of Modulus. Write
$a=a_N$, $M=a_0/a$, $y=x_N$ and
$S_N=\exp((\log\log y)^2)$ as in Force.
Use $Z_N,h_N,t_N,\beta_N,g_0^2$ of
Modulus. The coupling squared in Hits
(1) is this same $g_0^2$.

At fixed selected period $d$ and
retained level $t$ take the measured
graph $W$, the ordinary rows with or
without the common noise and the
corrected equation rows of Cells §1.
Use any fixed finite list of positive
physical cell widths there and all
their coefficients with open colors.
The microscopic insertion is at $N$.
Write $F$ here for the stacked matrix
of the equation sources $\xi$ before
multiplication by the massless
half-overlap $D$. With the charge
matrix $C$ put $e=C^{-1}F^T\xi$.
Keep the sign from placing the
distinguished odd source first.
Use the root factor $\sigma=1$,
the common failure indicator $\chi_N$
of Surface, or $1-\chi_N$. For a
bounded lifted spin test $f$ the
direct term of Hits (1) is
$$
 \sigma\mathcal Q(\xi)=
 -\frac{Z_N g_0^2}{4h_Nt_N}
     \sum_{\substack{o\\\mathrm{fine\ sites}}}
           \sigma(o) f(ao)
             \gamma^\nu e^i(o)\,e^TC
                    (\mathcal X_{\nu i}(o)D)e.                     \tag{1}
$$
The direction uses the Euclidean
pairing and $i$ the adjoint pairing
in the orthonormal color frame.
The two link placements in
$\mathcal X$ are the ones in
Supercurrent (9). No derivative
in (1) acts on a cell transport.
The sign and the order of $e$ are
those of Hits (5). We use (1)
for the full term or the sum on
either selected charge, projecting
the three original slots before
the replacements.

For each fixed coefficient the
following estimates hold, uniformly
on supported original links for the
first and uniformly in $W$ for
the second,
$$
 \boxed{\displaystyle
  | \sigma\mathcal Q |_{\rm coeff}
       + |\mathcal L_N(W;\xi)|_{\rm coeff}
    \ \le\ C_{d,f}\frac{\sqrt a\, Z_Ng_0^2}{h_N t_N}
    \ \le\ C'_{d,f}\,\beta_N^{-1/2} .}                             \tag{2}
$$
Here $\mathcal L_N$ is the corresponding
projected short singlet of Hits §1.
Constants can depend on the fixed
widths, number and bounds of the
polarizing vectors. More generally,
the first inequality on the exact
term holds whenever the three assigned
equation columns have coefficient
suprema bounded by a constant times
$a^{3/2}$ at **each** original site.
For the short singlet we use the
stated cell geometry.

Indeed $|e(o)|_{\rm coeff}\le C a^{3/2}$
by Cells (3), since a cell of width
$u$ has side $b=u/a$ in bonds,
$u^{3/2} b^{-3/2}=a^{3/2}$ and every
adjoint transport has norm one.
Neither a partial prefix nor a
reversal changes this estimate.
Orthogonal signs account for the spin
lift. The number of ways to assign
three polarized entries is bounded
independently of $N$.

At a fixed root the differentiated
matrix satisfies
$$
 \sup_{o,\nu,i}
 \sum_{\substack{l,m\\\mathrm{fermion\ coordinates}}}
       |(\mathcal X_{\nu i}(o)D)_{lm}|\le C .                      \tag{3}
$$
The same bound holds for the sum of
the block bounds before summing the
chains in Hits, including the short
selection. We detail the uniform
constant. Use the fixed power of
$1-H^2/256$ of Rotation §2, where
$H$ is the Hermitian Wilson kernel
there. In the expansion of Breaking,
Lemma 1, a chain of $n$ such blocks
with one end fixed costs $C e^{-cn}$
without derivatives. A differentiated
block at the prescribed link has
two endpoints in a ball of fixed
radius and a bounded first derivative.
The same argument applies to the
fixed residual power or the Wilson
factor at the end. Read the preceding
blocks backwards using self-adjointness
of the power and the following ones
forwards. Sum over both free ends.
The sum at length $n$ costs at most
$C(1+n)^{C'}e^{-c'n}$ with $c'>0$,
including the choices of the hit block.
These bounds follow with just one link
derivative on the actual supported
links. They use no derivative order
growing with the schedule. Taking
absolute values on individual paths
inside a block would not give this
estimate. The two placements, the
charge matrix and the Clifford entries
cost fixed factors. Summing the chain
series gives (3).

For $\mathcal L_N$ keep any of the
required positions and suffixes
before summing. The prefix projection
in Hits (2) has operator norm one,
since the color volume tensor has
squared norm six and the divisor
is six. The short coefficient uses
the nonnegative original vacuum
mean with total mass one as in
Application §5. Thus the very same
sum of absolute bounds is sufficient.
There is no count of extra roots for
either of the two ends and no factor
for the length of the transported
suffixes. For both terms the remaining
estimate is exactly
$$
 \frac{Z_Ng_0^2}{4h_Nt_N}\,
       C_f\left(\frac{d}{a}\right)^4 (a^{3/2})^3
     =\frac{C_f d^4}{4}\,
                \frac{\sqrt a\, Z_Ng_0^2}{h_Nt_N}.
$$
Modulus (3) proves (2). In particular
no power of $y$ has been put into
the constant multiplying this last
quotient.

## 2. Variation on the full coefficients

Use $\nu$ for the original normalized
coefficient measure of Hits on the
graph and retained history, with the
centered output in its exterior Hilbert
norm. Here $\nu(\sigma\mathcal Q)$
inserts (1) on the same links before
taking any remaining coefficient.
Let $\nu^0$ omit just the direct
incidences between the distinguished
position and the elementary rows.
All mixed terms with the other positions
are kept according to Cells. For a
fixed finite list as in §1,
$$
 \begin{split}
 \|\nu(\sigma\mathcal Q)\|_{\rm TV}
   &\le C_{t,d}\,\beta_N^{-1/2},\\
 \|\nu(Z_N\sigma b_{\rm overlap})
          -\nu^0(Z_N\sigma b_{\rm overlap})\|_{\rm TV}
   &\le C_{t,d}\,\beta_N^{-1/2}.                                   \tag{4}
 \end{split}
$$
The norm is total variation. Here
$b_{\rm overlap}$ is the sixth row
in Application. Use first the smooth
profile bounds there. A bounded
profile in the pointwise part of
§1 suffices for (2).

To prove (4) use both versions of
Hits (3). In detail, project the
product of the exact triple with the
rest of the word as in Hits §§2–4.
The additional nonempty lists cost
$C_\epsilon a^{1-\epsilon}$ after the
projection of available paths, with
the three paths fixed for that
projection. A chain length beyond
$\lceil\sqrt y\rceil$, roots on faces
or near the measured walks and long
suffixes have the estimates of Hits
§3. The short singlet with no remaining
slots is the $p=3$ case of Hits §4.
This leaves, up to variation
$C_{t,d}e^{-c y^{1/5}\log y}$, the
measure
$$
      \widehat Z(W;\xi,\eta)\,\mathcal L_N(W;\xi)
         \big[(W_*H)\otimes\nu^\varnothing_{t,N}\big] .            \tag{5}
$$
Here $\eta$ are the ordinary sources,
$\widehat Z$ the elementary polynomial
of Cells (1), $H$ in (5) is product
probability Haar and
$\nu^\varnothing_{t,N}$ the unmarked
output. Every fixed coefficient of
$\widehat Z$ is bounded by Cells §2.
Retained (1) with no probes or input
coordinates gives
$\|\nu^\varnothing_{t,N}\|_{\rm TV}\le
C_{t,d}$. Thus (2) bounds (5). The
second line of (4) follows from the
same estimate and Hits (3) with all
direct incidences. This argument
bounds a **projected** variation.
An empty-output pointwise bound on
(1) alone would not justify (4) on
measured fermion coefficients.

In particular, for any physical
polynomial list $I$ at $t$ apply its
operators of Products (12) to the
full output. Their cost is bounded
at fixed $t,d,I$ by Hybrid §4. This
step applies even at coincidences of
the retained positions. On the
positive separation of Gauge §1,
Gauge (1), (7) now give
$$
 \boxed{\begin{split}
  \|\nu(Z_N\sigma\mathcal E_2)\|_{\rm TV}
     &\le C_{t,d,I}\beta_N^{-1/2},\\
  \|\nu(Z_N\sigma b_{\rm overlap})
       -\nu(Z_N\sigma(G_W+G_w))\|_{\rm TV}
     &\le C_{t,d,I}\beta_N^{-1/2}.
 \end{split}}                                                      \tag{6}
$$
Here $\mathcal E_2$ is the original
gauge equation, $G_W,G_w$ the Wilson
and collar forces. The gauge equation
includes both one-letter corrections.
For $\sigma=\chi_N$ retain the stronger
bound $C_{t,d,I}\exp(-S_N^{3/2}/2)$
of Application (12). All bounds are
coefficientwise and hence valid against
bounded Borel tests of the measured
graph. This proves vanishing without a
triple subtraction on these lists.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
