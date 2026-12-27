# Haar replacement to arbitrary powers of the microscopic spacing with the original marked slots

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap E13.2, with E07.2 and E12.2 inputs.
Li Botao, operator. OpenAI Codex GPT-6 /root, 26 December 2026 UTC.
Input main **b62ef8e5cb30162575d963b79cdc50c22c298c0d**.

Use the [November manuscript](https://github.com/yang-mills-group/OpenAI-informal-20261115/tree/6ca21d98b4022263fd7f2a3de5b5913b8495ee02),
PDF blob **693327be07b624cd7c98344da10f6c6bab533fbb**.
Use §§7.1, 8.7.2 and 10.1 on frame selection, the bond
predictor and the shared block likelihood. In Proposition 118.6
and Lemma 118.7, pp. 954–955, use the numerator transfer
before normalization and the support of the substitutions.
Use the adjoint estimates below on their actual trajectory,
conditional on their hypotheses. All references in this note
to the shrinking chart tests are those of these estimates.

* [Common §§1–4](overlap_schedule_common_dec26.md)
  **c07cdcd69795530093b3566ba10ce8640ca61923**.
* [Step (1)–(4)](overlap_schedule_step_dec26.md)
  **6733e4b85872a5f19ef58c725d7b51242c4d2bd8**.
* [Variation (1)–(8)](overlap_joint_schedule_variation_dec26.md)
  **12bdbf486f0432f8c14c37b4f4e2107536bf0b27**.
* [Passage (1)–(7)](overlap_joint_schedule_passage_dec26.md)
  **38643b7d3b4d7afff33f193983795526fad3569c**.
* [Conditional §§1–3](overlap_division_conditional_dec25.md)
  **4d84092270ce5f5e2ca81398c493a138155552e5**.
* [Fourier §§1–4](overlap_division_fourier_dec25.md)
  **09baae0e88e4283b77593fab9511b444aa374ec3**.
* [Bonds §§2–5](overlap_division_bonds_dec24.md)
  **0157b76ac8630424d3350289350ca878c2e59a84**.
* [Moving §§1–3](overlap_division_moving_dec24.md)
  **b5982635eb9b6684ffd25ef458cc7a617da4b343**.
* [Transfer §§1–4](overlap_antiperiodic_transfer_dec25.md)
  **1a67011c9425be742cd5cff4acbcb73e3a67962d**.
* [Products §5](overlap_schedule_products_dec26.md)
  **6e9b4c707fe61b3e652d119cd70eb058fc749b41**.

## 1. Estimate at fixed period

Use the massless adjoint Majorana overlap theory of Common,
with periodic SU(2) links, spin antiperiodic in all four
directions, trivial center background and all components
with their saturation coefficients. Fix the period $d$ and
a level $t$. Write $a=a_N$, $y=x_N=x+(11/(3\pi^2))\log(a_0/a)$
as in Passage. In particular $y$ tends to infinity and the
bare $\beta$ is between fixed positive multiples of $y$.
Use the full history measure $d\mu$ down to $t$ and the
vacuum $\mathcal Z$ of Variation. For an ordered list $I$
of at most $m$ specified **microscopic** centered coordinates,
where $m$ is fixed, write
$$
           d\rho_{I,t}=\mathcal Z^{-1}T_{I,t}\,d\mu .
$$
As in Variation (1), $T_{I,t}$ retains **every** output
coefficient at $t$ in the exterior Hilbert norm. No spectral
inverse at a gauge configuration is involved. Positions and
spin and color slots in $I$ are arbitrary, possibly coincident.

Let $W$ be an ordered fundamental product with a stretch
of at least $D_*=\lceil a^{-1/20}\rceil$ successive bonds
on which to make selections. Use a straight interval of at
most one circuit, or a monotone path on a lift of spans at most
half the period as in Passage §3. On the stretch each of its
bonds is used once in $W$, in either orientation. The factors
outside it must be fixed upon varying the selected bonds.
We may exclude a fixed number of windows of radius
$100H$ around specified sites, including the sites of $I$,
where $H=\lfloor a^{-1/100}\rfloor$. On a full circuit first
take a half interval. All choices below can be made using
positions alone.

For each $P>0$ we can choose bonds in this stretch so that,
with $D$ the complementary data, and $dg$ probability Haar
measure on SU(2),
$$
 \boxed{\displaystyle
   \big\|(W,D)_*\rho_{I,t}-dg\otimes D_*\rho_{I,t}\big\|_{\rm TV}
                 \le C_{d,t,m,P}\,a^P .}                           \tag{1}
$$
Here the constant can include the fixed window count.
Use the full variation norm, with the indicated Hilbert norm
on values. Keep in $D$ all other microscopic bonds, all
auxiliary bonds, forests and reference choices of Conditional §1.
Exclude **all** selected bonds, including the reserves below.
No quantity recomputed from them may be read through $D$.
The output ket itself retains its full dependence on them.
A measurable contraction depending on $D$ can be applied to
both measures in (1), even when it tests their output slots.
Any fixed power of $1/a$ multiplying (1) is paid by increasing
$P$ before making the selection.

Passage (7) on shorter stretches gives any fixed power of
$1/y$. That estimate alone cannot absorb even the first
polynomial bound of Products (12) at $t=N$. In (1) the
**observed output** $t$ stays fixed. The physical marks at
$N$ will enter by expansion into the lists $I$.

## 2. Conditional charts on a large set of bonds

Let $j=J_N$ be the current index in Step. Use the first row
of Passage (1), with its bound of $y^2$ additional separated
groups. The two inputs needed here for the same list $I$ are
as follows, writing $\varepsilon=10^{-9}$ and using the
flag scale $S_N$ of Variation.

* With one unit left derivative on each of $k$ separated
  microscopic bonds and $q$ required events at separated
  positions, Passage (4) gives
  $$
   \mathcal Z^{-1}\int {\bf1}_{\mathcal B}
               \|\partial_{\rm list}T_{I,t}\|\,d\mu
      \le C_{d,t,m} y^{m\varepsilon/2}y^{-k/16}
                                      e^{-q S_N^{3/2}/2} .         \tag{2}
  $$
  Take zero derivatives for the event estimate, or use
  Passage (2) with zero lengths. The quantity $\mathcal B$
  requires all the specified flags or large first noise
  chords. The increasing group count is covered by the
  first row, also at $k=0$. In particular no constant
  $C_{d,t,m}$ per event is needed.
* For a nontrivial irreducible representation of dimension
  $n$ use $b'$ separated segments as in Passage §3.
  For any matrix entry of its value at $W$, the variation
  of the corresponding coefficient measure on $D$ is at
  most
  $$
                C_{d,t,m}y^{m\varepsilon/2}y^{-b'/32}.              \tag{3}
  $$
  This follows from Passage (6) with the original $m$
  slots and the characterization of variation by measurable
  linear functionals of norm at most one. We may insert
  an extra factor of modulus at most one independent of
  the selected **segment** bonds, provided it uses only
  the other bonds and the conditioned data. The conditional
  argument holds at fixed values of all these arguments.
  In particular the extra factor need not be a function
  only of $D$.

For clarity, the segment uses
$M=\lceil C_1\beta\log\beta\rceil$ bonds at spacing $d_L$
as in Passage §3. Each first-step predictor uses the
window of §7.1 of the manuscript, with one selection per
site or bond, reversed by inversion. With the first output
and choices fixed, selected links are independent in the
conditional gauge measure by disjointness of all affected
factors. On the chart the minimizing branches have
likelihood one by §8.7.2 and the axial comparison of
§10.1. The density still contains the predictor price
of Conditional (1). The Majorana ket remains inside
the integral. The telescoping mean replacement in the
segment uses at most one derivative in (2) or one failure
event per segment, including the actual first output
likelihood. The bound is uniform in $n$ because
$$
 \frac{\min(n/\beta,\beta^{-1/2})}{\min(n^2/\beta,1)}
           \le 1\qquad(\beta\ge 1,\ n\ge2).
$$
The same proof permits a reversed link. We will not take
the norm of the integrand before this replacement.

## 3. Paying for chart failures before Fourier summation

Take
$$
 p_*=8,\qquad R=\lceil y\rceil,\qquad
 b'=\left\lceil 400(P+1)\log(1/a)/\log y\right\rceil .               \tag{4}
$$
In addition to the segments of (3) take $p_*$ lists of $R$
reserve bonds. Place all segments and individual reserve bonds
in separate intervals with gaps at least $1000H$ and with
the specified windows excluded. Use a larger fixed multiple
of $H$ for the exclusions if necessary. On a monotone lift
each ball of radius $C H$ meets at most $C' H$ steps in
all, by coordinate monotonicity, the span bound and the
finite number of relevant images. For a straight circuit
the half-interval choice gives the same result. In the
lifted sum metric a monotone subpath has exactly its length
as endpoint distance. Thus the segment gaps ensure the
distances required in Passage, even after allowing the
first-step windows. The total length required, including
the exclusions, is at most
$$
         C\big((1+b'+p_* R)H+b'd_L M\big)<D_*/2
$$
eventually, by the delay on $C_1d_L$, the relation of
$y$ to $a$, and $1/100<1/20$. One can also use a longest
interval left after the finitely many exclusions, since
the ratio of this length cost to $D_*$ tends to zero.
The count $b'+p_*R$ is less than $y^2$ eventually.
No simultaneous estimates on $b'M$ derivatives are used.

For each reserve bond $e$ let $u_e$ be the indicator of
the two complement requirements of Conditional §1 times
the smooth radial cutoff of Fourier §3. It takes values
in $[0,1]$, is one on the smaller successful ball and
vanishes outside the chart of radius $3r_0/4$. At fixed
complement the requirements have no dependence on the
link itself. Different reserves use disjoint fine windows
and none meets a segment. On the original measure
$u_e\ne1$ implies a flag or a large noise chord in that
window, by the argument of Conditional §1 at $r_0/2$.
There are at most $C'_j$ choices for this event with
$C'_j$ among the delayed first-step costs of Passage.

For list $l$ in selection order define
$$
     U_l=1-\prod_{\substack{e\\\mathrm{list}\ l}}(1-u_e),\qquad
     U=\prod_{\substack{1\le l\le p_*\\\mathrm{lists}}}U_l .
$$
The input measure may be replaced by $U\rho_{I,t}$ on
both sides of (1) with total error bounded by
$$
   2p_* C_{d,t,m} y^{m\varepsilon/2}
                (C'_j)^R e^{-R S_N^{3/2}/2}
                      \le C_{d,t,m,P} a^P .                        \tag{5}
$$
Indeed $1-U\le\sum_l(1-U_l)$ where the sum is over the
lists. A nonzero summand requires a failure at every one
of its $R$ bonds. Use the union bound over the choices of
one witness per bond in that list. Use (2) once with $q=R$
and $k=0$. The windows preserve the required separations.
For the last inequality,
$S_N^{3/2}/2-\log C'_j$ tends to infinity by the same
delays as in Passage §3, $R\ge y$ and $\log(1/a)\le C y$.
This argument uses no independence of the failures in
the signed integral. It charges the error once, before
summation over representations.

## 4. Uniform variation of the Fourier coefficients

For an entry in dimension $n\ge2$, integrate that entry
at $W$ against $U\rho_{I,t}$ with the complementary data
retained. By (3) its variation is at most the bound there.
For the second estimate expand each list by
$$
      U_l=\sum_{\substack{e\\\mathrm{list}\ l}}
          u_e\prod_{\substack{e'<e\\\mathrm{same\ list}}}(1-u_{e'}).
$$
There are $R^{p_*}$ terms in the product. In each term
there is one distinguished smooth factor per list.
All the earlier factors are fixed when its $p_*$
distinguished links vary. This remains true of the
complement tests. In particular no derivative is taken
of an indicator or of a measured argument in $D$.

For each distinguished link apply the negative group
Laplacian to the matrix entry and divide by $n^2-1$.
In the three left directions of Fourier §3 integrate
by parts once in that link. The cutoff has compact
support in the successful chart. Each differentiated
representation factor costs at most $n$ in operator
norm, since the bond occurs once. These bounds multiply
on distinct bonds, in the given order. A derivative
moved to the cutoff costs at most $C'_j$ and one moved
to the gauge density at most $C'_j y$ times that density
there by Conditional §2. All affected weights on this
chart are smooth. Unaffected zero factors can be kept
outside without division. When derivatives hit the
ket, (2) applies on their sublist with $q=0$ after
taking absolute values and dropping the restrictions.
In particular there is no differentiation of a
normalized Pfaffian. Since $n/(n^2-1)\le 2/n$, the
variation is bounded by
$$
 C_{d,t,m} y^{m\varepsilon/2}
        \min\left\{y^{-b'/32},
               \left(\frac{C'_j R y}{n}\right)^{p_*}\right\}.        \tag{6}
$$
The estimate was on each matrix entry tested against
any measurable unit dual vector on $D$. No basis count
of output fermion slots is required.

In the difference in (1) for $U\rho_{I,t}$ the trivial
representation cancels exactly. Inversion in variation
costs at most $n^3$ per dimension by the $n^2$ entries
and the inversion factor $n$. For completeness, form the
series by multiplying the coefficient measures on $D$ by
the dual matrix entries against Haar on the other factor.
It converges absolutely in the norm of measures by (6).
It has the required coefficient measures by orthogonality.
Equality follows by density of matrix coefficients on the
compact group, tested on each measurable set in $D$,
then uniqueness on rectangles. Thus singular measures on
the complementary data are allowed.

Split the sum at $n_0=\lceil a^{-(P+1)}\rceil$. Its two
parts together cost at most
$$
 \begin{aligned}
 C y^{m\varepsilon/2}
   \left(n_0^4y^{-b'/32}+(C'_j R y)^8n_0^{-4}\right)
 &\le C y^{m\varepsilon/2}
     \left(a^{(25/2-4)(P+1)}
                      +(C'_j R y)^8a^{4(P+1)}\right)\\
 &\le C_{d,t,m,P}a^P .                                             \tag{7}
 \end{aligned}
$$
Here $C'_j$ can increase a fixed number of times with
the first-step constants allowed in Passage. In particular
$\log(C'_j R y)/\log(1/a)$ tends to zero. Together with
(5) this proves (1).

The selection is allowed to depend on the locations of
a fixed finite number of microscopic stencils. For a
sum of terms with different stencils, apply (1) to each
term with its **own** unobserved bonds. Its two images
on the actual measured arguments must be the same maps
for the terms to be added. We have proved no estimate
on a joint observation recording the chosen bonds or
all those different complements.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
