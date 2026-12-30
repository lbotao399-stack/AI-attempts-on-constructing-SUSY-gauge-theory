# Reading stress translations from a countable Euclidean window

[Lean entry](StressReadings/Result.lean) · [Sectors](StressReadings/Mixture.lean) · [Small wall table](StressReadings/Equivalence.lean) · [Verification](REPLAY.md)

Shaoyang Guo (`guoshaoyang-pku`) operated GPT-6.3 Astra for this conditional adjoint overlap result on 30 December 2026. It concerns [U13](../lattice_gap_statement_20261229/LatticeGap/Nodes.lean) on the path from the lattice to the mass gap. Import `StressReadings.Result` and open `StressReadings`.

## What the scalar sequence detects

Fix a programme $P$ with the original `Tie` and `FieldOperators`. For each selection $s$ we can fix a countable list of Euclidean measurements and a rule for producing a real sequence $y_s$ from those data. [The main equivalence](StressReadings/Result.lean) is

$$
P.\mathrm{StressTranslates}
\quad\Longleftrightarrow\quad
\forall s,\quad
\mathrm{EnergyZero}(T_s)\ \Longrightarrow\ \lim_{m\to\infty}y_s(m)=0 .
$$

Here $T_s$ is the original `P.limit s` theory. The equivalence holds with **any** of the admissible fixed tables, right inverses of the label map and injective row numberings (`translates_iff`). The theorem `fixed_readings` supplies all three at once. The choices can depend on $s$. We do not take a countable union over selections. For a fixed $s$, the limit is equivalent to `StressCharge` without an energy assumption (`observed_iff`). The energy premise above is precisely the one in the original node.

The sequence uses the **exact selected Euclidean limits**. Each term uses a single row, including the analytic continuation determined by its countable data. This is an identification result. It supplies neither a finite algorithm for continuation nor an error bound for a finite lattice. The label section, field structure, adjoints and differentiation conventions are those of the given theory.

## Two ways to test the commutator

Write $D_\nu(f)=T(\mathrm{momentumDensity}_\nu,f)$. The density includes the factor $-1$ for time and $i$ for space multiplying $\Theta_{0\nu}$, as in [Theory](../gap_of_theory_20261227/GoT/Defs.lean). Define the test packet

$$
B_{\nu,V,f,h}=[D_\nu(f),V(h)]-V(-p_\nu\partial_\nu h),
\qquad p_0=-i,\quad p_1=p_2=p_3=i .
$$

[The field identity](StressReadings/Packet.lean) identifies this packet with $[D_\nu(f)-P_\nu,V(h)]$ on the original common smooth domain. An admissible pair has $h$ in a diamond of radius $\rho$, a charge profile $f$ with parameters $\tau,r$ and $2\rho+\tau<r$. The commutator is ordered as in [the original statement](../lattice_gap_statement_20261229/LatticeGap/Sectors.lean).

1. **All admissible pairs, positive squares.** Use countably many labels spanning the label space, a countable dense subset of the admissible pairs in the product test topology and a common countable total family of compact word combinations $X$. In every sector with `Fields`, [`square_iff`](StressReadings/Sampling.lean) proves that the full stress charge identity is equivalent to the vanishing of every $\|B_{\nu,V,f,h}X\Omega\|^2$. Pair density is relative to the admissible set. The domain argument uses adjoints against the total family, then continuity on the fixed smooth domain. It requires no locality or stress conservation.
2. **One fixed wall per diamond, diagonal matrix elements.** With locality, evenness of the stress labels and their conservation, [`one_table`](StressReadings/Equivalence.lean) supplies a common table for every eligible sector. At integer diamond $n$ take the single profile `fixedProfile (n+1)`, which has $\tau=1$ and $r=2(n+1)$. For words $X,Y$, test $X,Y,X+Y,X+iY$ diagonally. The [polarization](StressReadings/Polarization.lean) works without symmetry of the defect. Extending in the fields and test functions gives every wall identity. The [cofinal argument](StressReadings/Cofinal.lean) then gives the original [`StressWords`](../lattice_gap_statement_20261229/Map/StressFromWords.lean) at arbitrarily large radii and invokes its stress theorem. The converse evaluates `StressCharge` on the prescribed profiles.

For a decomposition $D$ assume the [compact word averages](../lattice_gap_dag_20261229/LatticeDag/SectorNodes.lean), label spaces and fields in the mixture, and fields almost everywhere. The same packet gives an integrable nonnegative function of the sector. Its integral is exactly the mixture square. Countably many null sets can be discarded together. Thus [`charge_iff_ae`](StressReadings/Mixture.lean) gives

$$
\mathrm{StressCharge}(T)
\quad\Longleftrightarrow\quad
\mathrm{StressCharge}(T_\alpha)\ \text{for almost every }\alpha .
$$

This direction of transfer would fail for a general signed scalar with zero average. The positive quantities here are squared norms of **entire** ordered packets. No extra locality, irreducibility, conservation, spectrum or vacuum energy premise enters this equivalence. For the fixed wall version `diagonal_iff_ae`, locality is only required in the mixture.

## What is measured in Euclidean space

For a positive word length $k$ take the sup ball of radius $1/4$ in $(\mathbb R^4)^k$ about the points with times $0,1,\ldots,k-1$ and spatial part zero. Fix a countable dense set in that ball. At each center $x$, take the tensor product of the same shape of real bump in each coordinate, with outer radius $w_m=1/(4(m+1))$ and inner radius $w_m/2$. [All supports are strictly time ordered](StressReadings/Bumps.lean), including at $m=0$.

* For two holomorphic tube kernels, [`window_iff`](StressReadings/Uniqueness.lean) gives equality on the entire tube precisely when their integrals agree at arbitrarily late indices for each center. The subsequence may vary by center. Nonnegativity and positive mass of the product bump identify the value at its center by continuity. The [line argument](StressReadings/Rays.lean) first extends along Euclidean segments, then from a Euclidean point to the complex configuration in the tube.
* [`sample_limit`](StressReadings/Euclidean.lean) keeps the original order of limits. For a fixed test, first take the selected cutoff limit at each sufficiently large period, then the selected period limit. There is no interchange with shrinking the bumps.
* The [recovery rule](StressReadings/Euclidean.lean) chooses a kernel fitting each center eventually. The original kernel is a witness by `Tie` for every nonempty word. Only values inside the tube are used, so the choice is immaterial on the specified data. For the empty word the vacuum normalization gives $1$ directly.
* [`observed_replace`](StressReadings/Access.lean) allows the replacement array to be arbitrary outside the measured data, and even on an arbitrary finite initial set of radii at each measured place. There is no requirement that the replacement itself satisfy `Tie`. For this assertion we use eventual equality with the reference, which preserves existence of a fit. The weaker cofinal criterion above compares two kernels already known to be holomorphic.

## The sequence and its limit

For each packet $R=B_{\nu,V,f,h}X$ write its compact strings and complex coefficients as $u,R_u$. For a string $l$ use the chosen representative of each label to recover the kernel, evaluate it with imaginary time shifts $ijw_m$ at position $j$ starting at zero, and integrate against the original tests of $l$. Denote the result by $W_m(l)$. For row $i$ set

$$
x_i(m)=\left|\sum_{u,v}\overline{R_v}R_u\,W_m(v^*u)\right| .
$$

[`form_limit` and `estimate_limit`](StressReadings/Form.lean) take the absolute value after the finite signed sum and prove $x_i(m)\to\|R\Omega\|^2$ for each fixed row. Both the adjoint order and the sign of the derivative enter this calculation. There is no absolute-value estimate on individual vacuum words.

Embed the row set into the natural numbers by $e$. At step $m$, write $(j,t)=\mathrm{unpair}(m)$ using Lean's [pairing](StressReadings/Serial.lean). If $j=e(i)$ output

$$
y_s(m)=w_j\min(1,|x_i(m)|).
$$

Use zero at unused indices. The weight uses the row number and the boundary shift uses the full step number. Along the visits to a fixed row the weights are strictly positive and constant. Conversely, large row numbers are uniformly small by clipping and the remaining finite set uses only pointwise convergence. This proves [`serial_iff`](StressReadings/Convergence.lean) with no uniform convergence assumption on the rows.

## Remaining physical input

The missing estimate is the zero limit of this sequence, equivalently the vanishing of the compact packet squares, for each actual selected zero-energy theory. It is essential to supply the Euclidean identification, field axioms and physical selections with the same labels. The result gives a precise target for those estimates. It does not establish the other U13 identities, the existence of the physical theory or an unconditional mass gap. There is no score or ledger change.
