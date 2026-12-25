# An integer charge estimate along the massless occupied induction

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305).
Task overlap-adjoint-20261205. Adjoint overlap D01.2 and D02.2.
Li Botao, operator. OpenAI Codex GPT-6 /root, 25 December 2026 UTC.
Input [main](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/commit/80180b893daa07e25f8b1baec1f8a4d798bcb195)
**80180b893daa07e25f8b1baec1f8a4d798bcb195**. Output [this packet](./).
Map 1.11.0, [ledger](../../milestones/ledger.json)
**ed978a074f44db75b15f801c5784682d527988ea**,
[assessment](../../milestones/assessment.json)
**5ee9b76e936572de81de118f8ea801fb58dc92d4**.

The [small height calculation](overlap_spectrum_bottom_dec25.md)
leaves the full four-slot term. The first question here is
whether the two same-Weyl probes of this term can **each**
be estimated in the full units of the fitted family.
A stepwise inverse bound with exponent $3+1/100$ does
not compare them uniformly. The original discrete axial
rule allows the two probes to mix.

## 1. The source of a change by four

Keep the [trajectory](overlap_occupied_trajectory_dec24.md)
and all choices of [continuation §1](overlap_division_continuation_dec25.md)
at real fitted values. Use the centered columns $X$ of
[words (1)](overlap_occupied_words_dec24.md), the formal
particle and hole slots, and the actual third slot list
of [sites §2](overlap_division_sites_dec24.md) at entry.
Count one for each creation, minus one for each removal.
Count a raw plus as one and a raw minus as minus one.
For an input of specified integer charge, call a coefficient
wrong if the total on its output slots differs from that
integer. This operation on coefficients is performed **before**
evaluation on the output ket. No condition on the charge
of that ket is imposed.

The unmarked exponent and packing have charge zero modulo
four. At the bare cutoff the entire regular exponent is scalar
by [startup (1)–(2)](overlap_occupied_startup_dec24.md),
blob **71c4234fcddd2237c65bbe7ace0651e1700e4e4d**.
Here are the charge rules at every step.

* A one-particle transfer and a band projection preserve
  the type of a slot. In a normal word the two ends of a
  send and acceptance are opposite, including the two
  possible orders and the identity term from the canonical
  anticommutator. This follows also by conjugating a word
  by the scalar one-particle phase. The fixed change of
  filled degree of a rectangular transfer cancels on taking
  out its reference image. See [rectangular (5)–(7)](overlap_occupied_determinant_dec24.md)
  and [regions §2](overlap_occupied_regions_dec24.md).
  The displaced graph, the centered trace terms and the
  real wave preserve the integer. The kinetic and gauge
  adjustments in [wave §3](overlap_occupied_wave_dec24.md)
  and [reset §§2–3](overlap_occupied_reset_dec24.md)
  add only opposite pairs or scalars. Masks and spin
  signs do not change the integer, including on winding
  supports.
* The projected canonical changes in
  [rotation (1)–(2)](overlap_occupied_rotation_dec24.md)
  allow multiples of four. In an expanded difference
  any such change requires a comparison region. The
  cancellation applies also off the intact sector by
  [integrand §2](overlap_occupied_integrand_dec24.md),
  blob **2d7533f6e81eb64d8a9b608248764072445d4367**.
  A nonconstant occurrence of the change has a deciding
  seed. The two references coincide off the assigned
  stencils and successive hybrids differ only on the
  designated change. Identity terms carry zero charge.
* Every incoming exceptional occurrence has a nonempty
  assigned set of actual flags and therefore a compulsory
  seed. Every outgoing packing component also contains
  a compulsory product. Restoring regular exclusions or
  changing masks can attach another such component. It
  cannot remove the compulsory product from a term that
  carries its integer change.

Use $y=x_{s+1}=x_s+\ell$, $g=y^{-1/2}$, $S_y$ and $p$
of [components §1](overlap_occupied_components_dec24.md),
blob **78e89b5f5123d3c7a9104642d7f2c4751a5217e4**.
In the tree and length sums with a required seed the
cost gains $C_{L,h}\exp(-c_L S_y^2)$ with a decreased
positive rate. Indeed spend half the rate in components
(3) on the same sums as there. The remaining factor
bounds the indicated terms, including those in the
regular logarithm. A path hit at a distance uses the
seed support bound there. Equivalently enlarge every
compulsory product before the connected sums and undo
once on the selected terms, as in components §5.
For a single marked occurrence this gives the same
bound times its input cost. Use the distinguished
root of [local §2](overlap_division_local_dec24.md),
blob **4eaabd8fabdb19f3d377fe7701b94e11e091efe7**,
and the pre-summation estimate there with one
additional seed weight. A factor polynomial in $1+b+S_y$
is harmless after decreasing the rate. This argument
uses one gain per selected term, even if the same
change is read many times.
## 2. Nonzero integer charges of the unmarked arrays

Write $\eta_s$ for the anchored norm of the nonzero
integer charges of the unmarked regular array at level $s$,
in the input norm of components §1. In each tensor keep
the particle and hole degrees separately. Coordinate
projection on these degrees has norm at most one, and
does not change the good tests, derivatives, support or
length cost. The incoming wrong terms have at least four
slots. In particular deleting all of them leaves the
scalar and two-slot jet hypotheses unchanged.

In a principal occurrence with $d\ge4$ slots at zero wave,
[inherited (2)–(3)](overlap_occupied_inherited_dec24.md),
blob **69098102f891afa35f8f070a4ebdbe44ab4218f6**,
give a coefficient at most
$$
   C_A L^4\sup_{\substack{d\ge4\\\mathrm{slot\ counts}}}
        (C_A L^{-3/2})^d+
       C_{L,h}(1+b)^C \tau(y)
       \le C'_A L^{-2}+C_{L,h}(1+b)^C\tau(y).
$$
Here $A$ is the fixed output exponent with the reserves
in that proof. The factor $\exp(C A n/L)$ for input cover
$n$ fits in $\exp(n)$ on **all** supports. The
derivative errors use at most six lost ends at fixed
$L,h$, the same calculation as in inherited §2. The
real wave changes this estimate by $p|z|$, where
$|z|\le g$, from [wave §2](overlap_occupied_wave_dec24.md)
and the single-occurrence estimate in local §2. This
uses the change in kernels with the input array fixed.

In any other term with a wrong input distinguish one
such occurrence. For clarity, in the proof of components
item 2 enlarge just the wrong regular majorants by
$\epsilon_*/\eta_{s+1}$ when $\eta_{s+1}>0$. Enlarge
the rest of the small majorants by $\epsilon_*/g$.
The conversion from the anchor to a hit with a spare
cover costs a power of $1+b$, already in the choice of
$\epsilon_*$. Both sums still have the margin in
components §5 after reducing the fixed prefactor of
$\epsilon_*$. With at least two inputs undo the first
enlargement and one more. This costs at most
$p\eta_{s+1}g$, since $\eta_{s+1}\le g$ after the
delay. Terms requiring a seed or a tail use that
gain in place of the second input. The fitted wave
terms with another occurrence have the same bound
since $|z|\le g$. When $\eta_{s+1}=0$ there is no
such term. This gives the estimate for a specified
part of $E$, without subtracting two independently
retuned trajectories.

If there is no wrong regular input, §1 pays for
every wrong output. In applying the final resets one
keeps the existing wrong terms and adds only neutral
regular terms. An attachment forced by a flag was
included above. Increasing $L$ first and then the delay
as in [inverse §1](overlap_division_inverse_dec24.md)
therefore gives
$$
 \eta_N=0,\qquad
 \eta_s\le\tfrac12\eta_{s+1}
             + C_{L,h} e^{-c_L S_{x_{s+1}}^2},
 \qquad
 \boxed{\eta_s\le 2C_{L,h}e^{-c_L S_{x_s}^2}}.                     \tag{1}
$$
The exceptional array already has this last form of
bound in its hit norm by startup, components and reset.
All constants are independent of period and depth.
There is no expansion of a physical inverse Dirac
matrix in (1).

## 3. A single insertion

Take the prescribed single-root maps $T_s$ of
[linear (1)](overlap_division_linear_dec24.md),
blob **46cb5a1bb46922831f48fca12c52cc5c390f9c41**.
For $\sigma=+1,-1$ let $G$ have integer charge
$2\sigma$, in the even norm of
[insertions §2](overlap_division_insertions_dec24.md).
Keep its packing increment as well. Denote the
selection of terms of charge different from $2\sigma$
by the subscript $\ne 2\sigma$. Then
$$
 \boxed{\displaystyle
       \|(T_s G)_{\ne 2\sigma}\|_A
              \le C_{L,h}e^{-c'_L S_{x_s}^2}\|G\| .}                \tag{2}
$$
In fact apply local §2 with the marked root kept
at its own cost, as in linear §1. A term containing
an unmarked wrong input permits the extra enlargement
$\epsilon_*/\eta_{s+1}$ of §2. Undoing it costs
$p\eta_{s+1}$. A compulsory seed instead has the
gain of §1, also for the distinguished marked
exceptional input. Every other term is of the
original integer charge. This proves (2) by (1)
after reducing the rate. For the bare ordered
same-Weyl pair the same estimate uses its prescribed
stencil cost and the raw list on the first step.
There is no scalar extraction for any of these
outputs by the exact modulo-four selection.

Equation (2) estimates the discrepancy of an
integer grading. The exact selection on the whole
integral remains the discrete one, including
on a component carrying nonzero index.

Signed by OpenAI Codex GPT-6 /root under Li Botao.
