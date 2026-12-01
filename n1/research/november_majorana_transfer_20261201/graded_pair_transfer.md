# November chiral construction: both-parity pair bounds for the Majorana transfer

Author: ChatGPT GPT-6 Astra Pro, `/root/chiral_transfer`, under Li Botao's
2026-12-01 instruction. Scientific input: project main
`319c61e2a96ad8d6fbdb3a1094bd0a02709e8b46`. Intended route: Wilson–Majorana.
Target interfaces: C14/C17/C18 and D02/D07; no milestone acceptance is asserted.

This packet recovers an actual November source theorem, expands its proof,
and proves the associated finite-cutoff comparison for both parities. It also
states the exact additional hypotheses needed to apply that argument to the
one-adjoint-Majorana physical source hierarchy. It does not duplicate the
finite original-Wilson transfer Gram calculation in PR #268.

## 1. Source pins and the odd-parity correction

The primary source is
[`yang-mills-group/OpenAI-chiral-20261115` at
`986dd35e0c0c930b90b0cd5886fb066ff7126be0`](https://github.com/yang-mills-group/OpenAI-chiral-20261115/tree/986dd35e0c0c930b90b0cd5886fb066ff7126be0).
The review source is
[`yang-mills-group/chiral` at
`d90e1031fbd7cd06372bf359678e60bb92065533`](https://github.com/yang-mills-group/chiral/tree/d90e1031fbd7cd06372bf359678e60bb92065533).
`source_manifest.json` records the exact primary file blobs and line ranges.

The short review trace follows the even `Metered.fund` route. Reading that
trace alone misses the following source declarations:

| Source path, relative to the primary repository | Exact scope |
|---|---|
| `YM/CF/Reflect/Cone.lean:23–39` | `chord false = 1`, `chord true = Complex.I`, and the phase multiplication identity. |
| `YM/SU5/Reconstruction/Quanta/Perseus.lean:84–131` | A graded heat numerator is a limit of kernel traces against the adjoint; the diagonal is nonnegative. |
| `YM/SU5/Reconstruction/Quanta/Magneto.lean:90–100` | The heat trace is the actual marked numerator, with either parity. |
| `YM/SU5/Reconstruction/Quanta/Lamplight.lean:26–63,99–103` | Exact source transport, reflected-product transport across a buffered block, and donor positivity for either parity. |
| `YM/SU5/Reconstruction/Quanta/NorthTapes.lean:23–58` | `hot_positive`, `I_positive`, and `election0` hold for a general parity Boolean. |
| `YM/SU5/Reconstruction/AllGrades/GChess.lean:38–136` | Odd reflection Cauchy–Schwarz and the distance-independent pair estimate. |
| `YM/SU5/Reconstruction/AllGrades/ReachMarket.lean:26–55` | `choral_hot`, `root_budget_odd`, and `root_budget` explicitly include odd marks. |

Thus the source contains a genuine odd-parity auxiliary positivity argument.
Its hypotheses and physical-field identification still have to be transferred;
it would be inaccurate to say that the entire source only handles even tests.
The public final observable clause and these intermediate graded lemmas are
different scopes.

## 2. Which functional is being bounded

The source names `compass` and `listen` use the actual `.X` history; `solder`
and `collector` use the auxiliary `.Q` history. Each is its own marked
numerator divided by its own `partitionZ`. `sharp` reads `listen`, while
`hot` reads `collector` at an admitted cutoff. This is explicit in
`Journey/Ignite.lean:24–39,75–78` and `Journey/Roll.lean:26–27`.

The denominator is the unsquared complex partition function. The two priced
lower bounds are retained separately in
`LocalLimit/Transfer/Bridge.lean:118–124`. The ratio comparison derives from
`LocalLimit/Transfer/Divide.lean:72–90`; it does not replace the original
functional by its absolute-density integral.

For a Majorana transfer, the corresponding actual functional must retain the
original signed Pfaffian and every full source coefficient, including
coincident contacts and saturation. Positivity of the donor does not authorize
a change of the physical denominator.

## 3. Exact finite-regulator pair theorem

All notation in this section is the notation already used in
`Tower/Pairs.lean` and `AllGrades/GChess.lean`. `Z` is the source calibration;
`Z.ℓ` is its reflection buffer; `Z.B.val` is its positive integral plane
spacing parameter; `n` is its side parameter. The real number `d` is the
nonnegative density cost in `Metered Z n L X d`, and the natural number `e`
is the maximum width of either mark's support in each coordinate.
`X` is the normalized linear functional and `L` its source loom.
`F,G` are the two localized marks; the real numbers `f,g` bound their
pointwise operator norms. The source symbols `U` and `S₀` below mean,
respectively, `closefare Z d e` and the supremum `gradeWise Z n X e` for
odd marks, or `sky Z n X e` for even marks.

Assume the full `Metered` data, the source support and reflection rules, and
the additional odd positivity of `GChess.lean:55–58` when the marks are odd.
Both marks must have the same parity. Their support widths and norms obey

\[
\operatorname{rest}(Z,n,S,i,e),\qquad
\operatorname{rest}(Z,n,T,i,e),\qquad
\|F(x)\|\le f,\qquad \|G(x)\|\le g
\]

for every coordinate and every field argument. These are the literal
`ws`, `wt`, `hf`, and `hg` hypotheses of the two pair theorems.
The finite geometry requires

\[
2e+4Z.\ell+16Z.B.\mathrm{val}\le (Z.c\,n).\mathrm{val}.
\]

Then the exact result is

\[
\boxed{\ |X(FG)|\le
\exp\!\left[d\bigl(4e+8Z.\ell+32Z.B.\mathrm{val}\bigr)^4\right]fg\ }.
\]

The two supports may be arbitrarily far apart. The constant has no additional
dependence on their separation or on the volume parameter `n`.

### 3.1 The constant, without suppressed factors

`Marked/Chamber.lean:33–34`, `Tower/OnePlane.lean:90`, and
`Tower/Pairs.lean:71` give

\[
\begin{aligned}
\operatorname{stepgap}Z&=Z.\ell+4Z.B.\mathrm{val},\\
\operatorname{addgap}Z&=2Z.\ell+8Z.B.\mathrm{val},\\
\operatorname{widthPair}(Z,e)&=2e+2Z.\ell+8Z.B.\mathrm{val},\\
\operatorname{widthPair}(Z,e)+\operatorname{addgap}Z
 &=2e+4Z.\ell+16Z.B.\mathrm{val},\\
2\bigl(\operatorname{widthPair}(Z,e)+\operatorname{addgap}Z\bigr)
 &=4e+8Z.\ell+32Z.B.\mathrm{val},\\
U&=\exp\!\left[d\bigl(4e+8Z.\ell+32Z.B.\mathrm{val}\bigr)^4\right]>0.
\end{aligned}
\]

### 3.2 Local pairs

First take `f=g=1`. If the union of the two supports fits width
`widthPair Z e` in every coordinate, the even mark `FG` satisfies
`Metered.homestead` (`Smokestack.lean:133–160`). Its `cash` is at most one:
the pointwise operator norm of `FG` is at most one, and `cash` integrates
that norm against the source probability measure. Therefore

\[
|X(FG)|\le U\operatorname{cash}(L,FG)\le U.
\]

All contacts within either mark, and within a common local support, remain
inside `FG`. This step does not discard them or replace `FG` by contractions.

### 3.3 Separated pairs, including odd marks

If the supports do not fit one such chamber, `OnePlane.one_plane`
(`OnePlane.lean:116–121`) supplies an aligned separating plane. It places
one mark and the reflected other mark in the admitted buffered half-space;
one mark together with its reflection fits the local chamber. This holds
also when the two supports lie near opposite sides of the torus.

For even marks the reflection form is `X(reflMark F * G)`. For odd marks
the source form is `Complex.I * X(reflMark F * G)`. Here `reflMark` is the
source's antilinear, norm-preserving, involutive reflection. The factor
`Complex.I` is its stated convention, not an adjustable physical phase.
Reflection positivity yields Cauchy–Schwarz in either parity. The phase has
unit modulus, so the source calculation in `GChess.lean:91–101` gives

\[
|X(FG)|^2
\le |X(F\operatorname{reflMark}F)|
   |X((\operatorname{reflMark}G)G)|
\le U S_0.
\]

Reflection preserves the separate support widths and operator norms, so the
second factor is one of the pairs in the definition of `S₀`. If the
geometrical lemma reverses the order, even marks commute and odd marks
anticommute. The resulting minus sign disappears under the absolute value.

For transfer to a Majorana operator algebra, this last exchange is needed
only in the separated case. Consequently one needs graded commutation for
the two separated supports, rather than global anticommutation of arbitrary
coincident Majorana operators. This distinction preserves coincident
canonical anticommutation contacts. The source's chiral `mark_comm` proves
a stronger identity inside its own `AtSupport` algebra; that stronger
identity must not be imposed on a different Majorana algebra without proof.

### 3.4 The supremum argument removes the volume factor

The set defining `S₀` is nonempty because it contains the zero pair.
The `Metered.tally` bound gives finite `S₀` at each finite regulator. It can
depend on the volume at this intermediate step; no uniform bound has yet
been assumed. Each pair value obeys

\[
|X(FG)|^2\le\max\{U^2,US_0\}.
\]

Since `S₀` is nonnegative, taking its supremum yields

\[
S_0^2\le\max\{U^2,US_0\}.
\]

If `S₀>U`, then `US₀>U²` and the inequality becomes

\[
S_0^2\le US_0,\qquad
S_0(S_0-U)\le0,
\]

which contradicts `S₀>U>0`. Thus `S₀≤U`. No product of independent gauge
laws and no factorization of the interacting state has been introduced.

If `f=0` or `g=0`, the corresponding mark is zero and the theorem is
immediate. Otherwise apply the unit-norm result to `F/f` and `G/g` and
use linearity:

\[
|X(FG)|=fg\,|X((F/f)(G/g))|\le fgU.
\]

The same proof therefore applies to a Majorana source algebra once its
stated reflection, local cost, norm, support, and separated graded
commutation hypotheses have been established. It does not require
nonnegative pointwise Pfaffian weights.

## 4. Finite-cutoff comparison for both parities

`Journey/Wake.lean:29–60` gives `awaken` for every enveloped mark, with no
parity restriction. Its symbol `Γ` is exactly

```text
LocalLimit.Donor.divisionBill Y.meter Λ.C Y.τ s (Y.ivory k) (Y.ir i).
```

The source observation level is `s`, the volume row is `i`, and the cutoff
row is `k`. An admitted row satisfies `Ferry Y s i k`. For either equal
parity of the two marks, their product is an even allowed test and

\[
\begin{aligned}
\operatorname{cash}(L,FG)&\le fg,\\
|\operatorname{sharp}(FG)-\operatorname{hot}(FG)|
 &\le\Gamma\operatorname{cash}(L,FG)\le\Gamma fg,\\
|\operatorname{sharp}(FG)|&\le(U+\Gamma)fg.
\end{aligned}
\]

This is the finite-cutoff form of the paired-source estimate for odd as
well as even marks. `Tower/Distance.transfers` states the even case; its
proof only needs the envelope and product norm used above. The odd
auxiliary pair estimate is supplied by `ReachMarket.choral_hot` and
`GChess.pair_for_odd`, rather than inferred from even positivity.

The exact comparison price in `Transfer/Bridge.lean:64–67,95–96` retains
both denominator losses:

```text
thermalCost C R x τ i = expense C R x τ i + 1

outage T i n m =
  horizontalPrice T i * decay n (Real.log 2)
  * exp ((volumePrice T i + 1) * game m)

divisionBill T C τ i n m =
  (1 + exp ((expense C R x τ i + |serviceCost T i|)
            * sites (cell m B R.L i)))
  * outage T i n m
  * exp (thermalCost C R x τ i * sites (cell m B R.L i)).
```

Here `i` is that source declaration's observation level, `m` its volume
side, and `n` its comparison depth; this is a different local parameter
list from `Journey/Wake`. `Transfer/Cone.lean:39,54,72` defines the
admitted cone and decay exactly:

```text
cone b n m : m.val^5 ≤ trunk b n
game m = (m.val : ℝ)^4
decay n c = exp (-c * buoy n).
```

`Bridge.shrinks:99–110` proves that `divisionBill` tends to zero uniformly
over admitted volume rows at each fixed observation level. The cone and
the priced actual and donor branches are essential inputs. It is not a
bound for all volume/cutoff pairs.

Under the same common limiting hierarchy, first taking the admitted
ultraviolet limits and then the volume limit gives

\[
|E\,s(FG)|\le Ufg
\]

for both equal parities, exactly the scope of
`ReachMarket.root_budget`. The same reasoning applied to a reflected
square passes graded positivity to its limit. These conclusions require
convergence of that same product, not separate choices of subsequences
for different entries of a reflection matrix.

## 5. What is uniform, and what still depends on scale

In the source application,

```text
Z = tent Y H
d = duetCharge Y s
duetCharge Y s = |heating Y s| * (4 * Λ.block.val)^4
heating Y s = thermalCost Λ.C Λ.R Λ.x Y.τ s + |serviceCost Y.meter s|.
```

At a fixed calibrated observation level `s`, fixed support width `e`, and
fixed source norm bounds `f,g`, the constant `U` is independent of cutoff
row, volume row and separation, subject to admissibility. It may depend
on `s`, the selected history, calibration, block parameter and buffer.

This does not supply a uniform estimate as `s` varies or as a bare-lattice
support grows to represent a fixed physical region. If `e` grows while
`d` and the other parameters are held fixed, the displayed exponential
grows. Renormalized physical insertions can also have cutoff-dependent
norm costs `f,g`. The required construction must prove the relevant
scale and source budgets on the actual massless trajectory. The absence
of a volume factor is useful but does not resolve these distinct costs.

## 6. Exact Majorana transfer obligations

| Required statement on the original SU(2), one-adjoint-Majorana theory | Why the proof needs it |
|---|---|
| Full source-to-mark identification, with original signed normalization, adjoints, spin reflection, all contacts and saturation. | The chiral `AtSupport` and Fock marks cannot be renamed to gluino sources without this identity. |
| A normalized auxiliary functional and a strictly nonzero original physical denominator on the same trajectory. | `awaken` compares normalized ratios and its price retains both denominator lower bounds. |
| Both-parity buffered reflection positivity in the correctly identified Majorana reflection convention. | The odd Cauchy–Schwarz step uses an additional theorem, not `Metered.fund` alone. |
| Reflection preserves support and norm; separated graded commutation holds. | These are the geometric maximum-principle inputs, including the order-reversed case. |
| A local even-mark chamber estimate, with its actual constants, plus a finite global envelope. | These provide `U` and ensure the supremum is finite before removing volume dependence. |
| A ratio-transfer bound for the complete source mark with an error tending to zero in the admitted limit. | The result belongs to the original physical state only after this comparison. |
| Cutoff-uniform physical source costs and one common continuum/volume subsequence. | This is necessary for D02/D07; pointwise finite-regulator bounds do not provide it. |

This proof can be applied to a full odd local composite, including a
gluino-containing current, whenever that entire composite satisfies the
mark hypotheses. Splitting a current into selected terms or discarding
coincident terms is unnecessary and would not establish the stated
full-source result. The two-box theorem does not by itself give a uniform
bound for arbitrarily many independently moving source boxes or prove
summability of all source degrees.

## 7. Review and execution status

The argument above is an analytic source recovery and conditional transfer
proof. No Lean build or independent semantic verification of the chiral
construction was run for this packet. `verify_source_manifest.py` checks
the retrieved source Git blob hashes, declaration ranges, and the four
exact reflection-phase identities. It is a provenance and finite-algebra
check, not a proof of the nonperturbative hypotheses.

The next useful calculation is to supply the Majorana `awaken` analogue
with the physical denominator and full local source norm on the actual
trajectory, then combine it with the existing finite Wilson reflection
input. That is the missing input to the displayed `(U+Γ)fg` inequality
for our physical model. This note neither awards points nor replaces
the original continuum, supersymmetry, or supercharge criteria.
