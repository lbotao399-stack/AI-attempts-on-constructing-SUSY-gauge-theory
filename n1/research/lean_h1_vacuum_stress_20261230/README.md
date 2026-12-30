# One vacuum measurement per radius for the stress normalization

[Issue 305](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/issues/305) · [Lean entry](VacuumStress/Gap.lean) · [Verification](REPLAY.md) · [Vacuum separation](../lean_h1_vacuum_identification_20261230/README.md) · [Local sampling](../lean_h1_local_stress_sampling_20261230/README.md)

Shaoyang Guo (`guoshaoyang-pku`) operated GPT-6.3 Astra for this H1 supplement and its verification on 30 December 2026.

One can test the weak normalization of the continuum stress tensor with at most one positive scalar measurement at each integer radius. It even suffices to retain one bit per radius. For any nonnegative tolerance sequence tending to zero, the normalization holds exactly when the fraction of failed tests tends to zero. The coefficient, the chart, the centers, the numbering and a common nonnegative heat time are fixed before running this test.

## What to measure

Choose a dense sequence of spacetime centers $z_i$. Use any injection of the tuples $(p,k,j,i)$ into the natural numbers. Here $p$ denotes the grade, $k$ a tensor basis element, $j$ the momentum component and $i$ the center index. [Quadratic](VacuumStress/Quadratic.lean) proves existence of a numbering when the spin layout has countably many copies. There are no spectator words in these indices.

At radius $n>0$ take the tuple with code $v_2(n)$, the exponent of 2 in $n$. Record zero at $n=0$, at a code outside the image, or unless $n>2(\|z_i\|+1)$. Otherwise use the shrinking test $f=\mathrm{localSample}(z_i,n)$, the chart label $a=C.\mathrm{label}(p,K_k)$ and the original stress window at radius $n$. Form the vector

$$
v_n=\big(\mathrm{stressAction}(C,\kappa,a,f,j,n)-\mathrm{momentumAction}(a,f,j)\big)\Omega.
$$

The clipped reading at fixed $t\ge 0$ is

$$
s_n=\min\{1,\operatorname{Re}\langle v_n,e^{-t P_0}v_n\rangle\}
    =\min\{1,\|e^{-tP_0/2}v_n\|^2\}.
$$

[Window](VacuumStress/Window.lean) checks that the original time window and the compact profile used for reconstruction give the same commutator on the indicated supports. [Stream](VacuumStress/Stream.lean) defines the reading. [Heat](VacuumStress/Heat.lean) uses the bounded symbol $e^{-t\max(p^0,0)}$, which agrees with the displayed one on the spectrum.

## What the data imply

Under point parity and chart coverage, fix any real $\kappa$. [Readout](VacuumStress/Readout.lean) proves the following equivalences.

* `weakNormalization C κ` holds.
* Arbitrarily late prefixes have arbitrarily small mean reading.
* For any chosen $r_n\ge0$ with $r_n\to0$, the set of indices with $s_n>r_n$ has natural density zero.

In fact normalization forces every scheduled reading to vanish, including the first one. If normalization fails, [Quadratic.witness](VacuumStress/Quadratic.lean) gives one tuple and $\epsilon>0$ with the unclipped reading at least $\epsilon$ at every sufficiently large radius. For its code $a$, all sufficiently late radii $2^a(2k+1)$ pass the clearance check. [Visits](VacuumStress/Visits.lean) proves the eventual lower bound $\min(1,\epsilon)/(4\cdot 2^a)$ on the mean over an arbitrary prefix. The same counting argument applies to the failure bits. This bound depends on a witness. The theorem supplies no universal finite stopping radius.

[Errors](VacuumStress/Errors.lean) also allows reported real numbers whose prefix sums differ from the true sums by $o(n)$. Test the absolute value of the reported mean along arbitrarily late prefixes. In particular, readings in $[0,1]$ may be replaced arbitrarily on a density-zero set. These are statements about the measured sequence. A fixed systematic error can change the conclusion.

## Why one vacuum column suffices

1. The stress commutator with a compact smear is a local polynomial. The momentum term needs a separate proof. [Translations](VacuumStress/Translations.lean) and [Current](VacuumStress/Current.lean) recover the derivative label by reading the momentum bispinor back through the Pauli matrices. This puts the difference itself in the compact polynomial algebra on the given smooth domain.
2. [Column](VacuumStress/Column.lean) applies vacuum separation in that algebra. To get a vanishing column, first fix a finite energy band. All its pairings have local continuous densities. Once the shrinking test clears the wall, the local commutator can be read in a fixed larger neighborhood of the center. Cofinal smallness suffices for each band and center separately. The sampling limit, density of the centers and exhaustion by the energy projections recover the entire column. [Recovery](VacuumStress/Recovery.lean) and [Exact](VacuumStress/Exact.lean) give the operator identity for every compact smear and hence the full translation limit.
3. [Resolution](VacuumStress/Resolution.lean) and [Tests](VacuumStress/Tests.lean) only require every fixed energy projection to factor eventually through the measuring operator with a fixed bounded left factor. This works for the identity, expanding cutoffs, the original buffer and any fixed nonnegative heat time. The inverse in the heat argument is bounded separately on each band. [Square](VacuumStress/Square.lean) also identifies the null space. [Native](VacuumStress/Native.lean) specializes the criterion to the original stress action.
4. If any required scalar test fails cofinal smallness, its failure persists above a positive threshold. This quantifier reversal gives the fixed witness used in the counting argument. It requires no common convergence rate.

## Conditional conclusion

[gap_from_crossings](VacuumStress/Gap.lean) takes the sampled label hypothesis from the preceding supplement and the binary test here. It retains the nonzero coefficient, the real-test identities, the continuum field and symmetry data, the tensor and separated tests, the orbit and test spaces, the Wilson identity and the listed collision and surface estimates. It returns a positive gap, vacuum annihilation, the rank-one low projection and the invariant bound on the joint support from the [original theorem](../mass_gap_h1_native_point_transfer_20261228/ContinuumCurrentGap.lean).

The vectors must come from the same physical normalization and continuum sector. Neither their measured values nor that sector are constructed here. No score or unconditional existence claim is made.
