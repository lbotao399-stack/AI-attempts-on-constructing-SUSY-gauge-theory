# Winding transfer for the unmarked occupied step

[Issue #1655](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/1655)
· fourth independent supplier for #907 · adjoint overlap D11
· 30 December 2026 UTC · operator Renko6626 · OpenAI Codex.

**Result conditional on the original A and November estimates.**
For the 28 nontrivial rank-two classes with no periodic free color,
the unmarked comparison of W/transfer §2 H1 can be made on the
actual generated arrays with the *already fitted A subtraction*.
There is a fixed spare exponential in the connected output cover
count, after local cancellations. For $\tau_s$ defined below,
$$
 \| B_s-\tau_s A_s\|_{1}
 \le 2 C_* w_s 2^{-2\lfloor n_s/(96b_s)\rfloor}
 \le C' w_s e^{-(\log2)n_s/(48 b_s)} .
$$
The norm has cover exponent one. The constant $C_*$ is independent
of the starting cutoff, resolution, large base coupling, class
and permitted side. At a sufficiently large initial side margin
the B regular and exceptional norms are therefore at most $w_s/500$.
This is a paper argument with a finite Lean verification of the
ownership, cover and induction steps. Its inputs and limits matter.

* [Repair](repair.md) gives an obstruction to pointwise transport
  of an arbitrary ordered net under vertex signs. A single chart per
  possible failure group preserves the actual A choice on small
  groups. Only large groups use the sign-normalized tree rule on B.
  Every such group forces linearly many *seeds in one compulsory
  product*. A small exceptional hit at just one flag would not pay
  for a large box.
* [Charts](charts.md) checks the projective hypotheses in the
  original unmarked integration, including dropped tests, both
  compression gaps, exact ket substitution, held coordinates,
  matching and the absolute component sums.
  [Generated](generated.md) gives the gauge energy, Gaussian
  cut, pressure comparison and low cumulant cancellations.
* [Comparison](comparison.md) proves the estimate. The raw
  $pg$ bound on both charts would fail. The proof groups the two
  low cumulants on lifted hulls, retains their signed mask changes,
  pays $O(L^4)$ on a principal difference *without* short zeros,
  and makes every scalar, wave and gauge adjustment with A data.
  It also checks the small weak-box bounds including a possible
  full-period stationary remainder.
* [Finite interfaces](mapping.md) and [verification](receipt.md)
  give the precise Lean boundary, references, commands and reviews.
  From this directory run `python3 -I -B replay.py` with either
  listed Lean on PATH and SymPy 1.14.0. No additional Lean library
  is imported.

## Exact scope and labels

A is `n1/research/overlap_adjoint_20261205` and F is
`n1/research/overlap_d11_nonexact_center_flux_20261226` at
`2132234d97c878a75827fbc268fe8642d228f42d`.
W denotes the local `positive_words` packet at
`8c24cb1ead6a933d3448a19077527f4b9e2f6d6b`.
A file named by a single stem, e.g. components, means
`overlap_occupied_components_dec24.md`. Division notes use
`overlap_division_…_dec24.md`. N with a page number is the
November informal manuscript pinned in [pins.json](pins.json).
$N$ in an equation is the starting depth.

At fixed physical side $d=3^i$ take $n_s=n_0dL^s$,
$n_0=32\cdot3^{j_0}$, $L=3^{k_0}$ and spacing
$a=1/(n_0L^N)$ on the physical lattice at depth $N$.
All sides are equal and even, with four AP fermion seams.
Use the $\theta=0$ links, one adjoint Majorana, and precisely
$$
 d\mu_B=\prod_e dU_e\prod_p W_{\beta_{\rm bare}}((-1)^{B_p}U_p),
 \qquad
 W_\beta(U)=e^{\beta\operatorname{Tr}U/2}\int f(V) f(U^{-1}V)\,dV
$$
with probability Haar, fundamental trace and the original
radius-$1/240$ collar. Take a closed binary plaquette field
with period matrix $b=u v^T+v u^T$ over $\mathbb F_2$ of rank
two, $\mathbf a=(1,1,1,1)\notin\langle u,v\rangle$.
Take $I=-i\sigma_1,\ J=-i\sigma_2$ and
$\Omega_\mu=I^{u_\mu}J^{v_\mu}$. The ordered product for a deck
shift $a'$ is $Q_{a'}$. At a positive crossing the periodic bond
is the cover bond times $\Omega_\mu$ on the right. Conjugate
cover links by $\Omega_\mu$ on translation. Commuting the two
crossing factors in a plaquette yields precisely the double-wrap
sign $(-1)^{b_{\mu\nu}}$, cancelled by the corrected weight.
Use F/anchors for cohomologous representatives, transporting all
spectators. This change preserves Haar. It does not compare the
integrals of different flux classes. The adjoint transitions
are diagonal signs with characters $v,u,u+v$, so the fermion
characters add $\mathbf a$. Of the $15\cdot14/6=35$ planes,
$14/2=7$ contain $\mathbf a$. The remaining 28 give the stated
gapped **flat reference**, without any assumption of a uniform
gap in physical gauge fields.

With $H_W$ the mass-one Hermitian Wilson matrix on the signed
adjoint shifts, use $D=(1+\Gamma\,{\rm sign}H_W)/2$,
$C_{\rm spin}=J_{\rm spin}^{-1}\Gamma$ and
$p(m)=\operatorname{Pf}(C_{\rm spin}[D+m(1-D)])$ in the positive
exponent, site, spin, real-color orientation $\operatorname{Pf}C_{\rm spin}=1$.
Here $m$ is a formal variable. In these classes the flux parity
is zero, $c_0=p(0)$ and $z_0=\int c_0\,d\mu_B$. The scalar is
undivided until integration. Kernel strata with $c_0=0$ are retained.
Source transport, if used in the empty-substitution identity, carries
the original rows and partners, with odd variables on the left,
equation rows before ordinary rows and the negative quadratic contact
of W/README. No estimates for their insertion are inferred.
There is no small positive sea mass or #1628 subtraction.

## Input contract for the estimate

The result is relative to W/H0 **with the original estimates before
summation and the indicated geometric choices**. In particular:

1. Use the A construction in
   `overlap_antiperiodic_hierarchy_dec25.md` §§1–3, trajectory,
   division_small and division_periods on the A band with all
   actual thresholds and selections fixed as the displacement varies.
   Use A09, F/anchors and A's one-site orientation, free strips,
   stationary arrays, classical, gauge and occupied coefficient
   estimates, including the A numerical cancellations. Use N
   §§7–16 and §§118–120 at the hypotheses invoked by A, in
   particular the absolute path, loop, window, guard, derivative,
   seed, cumulant and tree estimates before summation. For the
   loop budget use the A bounded history of screening §5. The
   proof here checks their projective use. It is not a new proof
   of the upstream estimates or of the A fixed point.
2. With $\ell=11\log L/(3\pi^2)$ use $x_s=x+s\ell$,
   $b_s=\lceil(\log x_s)^2\rceil$, $S_y=\exp((\log\log y)^2)$,
   $\tau(y)=S_y/\sqrt y$, $w_s=\tau(x_s)/\sqrt{x_{s+1}}$.
   In a step use $y=x_{s+1}$ and components (1) with
   $\|E\|,\|K\|\le16w_s$,
   $y/2\le{\rm Re}\,\beta\le2y$,
   $|{\rm Im}\,\beta|\le3y/(1+\log y)^{30}$, $|z|\le1/\sqrt y$
   for the trial wave. A rough $p$ denotes any of finitely many
   bounds $C_{L,h}(1+b_s+S_y)^C$. The physical bare coefficient
   is the finest Wilson coefficient minus $2\kappa$ of the collar.
3. As in components 23–35, fix all finite output reserves before
   choosing $L$ large, including exponent four after all mergers
   and the larger internal exponents used by N and A. Choose
   the letter weight $h$ large for inherited (3), the weak-box
   conjugation and the integration disks. Use the small stationary
   cap in the twice-weighted norm, the fixed ordered A repair
   and the raw-tree compatible column of integrand 35–44. Take
   the side margin and delay large enough for all fixed stencils,
   tag laws and buffers, all named local hulls well inside
   $n_s/32$, $C_L b_0\le n_0\le3 C_L b_0$ and (9)–(10).
   These are requirements on the original choices. No specific
   previously tabulated numerical tuple is certified by its final
   A norm alone. Once chosen, the A data and target stay frozen.
4. Use the actual records, with fixed priority, displacement
   and instruction choices, negative tests, assignment halos and
   history convention in repair.md and N p. 44. Linear variation
   uses their zero-padded union. The result is for this stable
   class of generated arrays. It does not assert the same
   transport rule for an arbitrary norm-bounded function of
   inactive frame tags. The A map $\tau_s$ retains all labels of
   stored diameter $<n_s/16$, pulls them back by the common
   lifted frame, and drops the rest for comparison only. The
   actual B calculation includes all its long contributions.

This supplies the unmarked H1 use in W/transfer §4 under those
inputs. In particular it leaves **H2**, the external marked
estimates, and the full R8 question open. It does not select
a generic displacement in place of a given fitted target,
prove invariance of a fit under altered repairs, prove an
interacting normalized bound at a specified displacement,
handle resonant or odd classes, or take any volume limit.
The cutoff tends to infinity first whenever an asymptotic
comparison is invoked.
