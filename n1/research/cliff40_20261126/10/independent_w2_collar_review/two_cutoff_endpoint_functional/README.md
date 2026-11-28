# Independent #182 math review: use only physical endpoints to normalize
Pin: [#182 90104ba3](https://github.com/lbotao399-stack/AI-attempts-on-constructing-SUSY-gauge-theory/blob/90104ba37aa3ee0bb7287765d5f58b8563cdecdb/n1/research/closure_gate_20261128/single_step_and_two_cutoff_closure.md), TC-2–TC-4. The algebra of TC-2 and TC-4 is correct. TC-3 as literal subtraction of normalized mixed states requires a lower bound on every intermediate signed partition: the stated c_p concerns only physical endpoints. Two fixed signed weights w0=(1,−1), w1=(2,−1) and density multipliers r0=(2,1), r1=(1,1) give both physical partitions =1 but hybrid w0·r1=0. This is a logical counterexample to the inference, not a claim that the true Wilson hybrid vanishes.

A direct repair avoids positing any hybrid floor. TC-4 is a linear functional L_{z,Z} in the four raw increments (ΔZ,ΔN1,ΔN2,ΔN12) once *physical endpoints* (z,n1,n2,n12) and (Z,N1,N2,N12) are fixed. Its coefficients can be chosen as:
   (−n12/(z Z) + n1 n2(Z+z)/(z²Z²),
    −N2/Z², −n1/Z², 1/Z).
Now split the raw increments into tuning / bulk / source legs before applying this one functional to each, using a common native observable/support identification across the endpoints. Every intermediate raw integral must exist, but it need not normalize. Source-leg ΔZ is zero when source only changes scalar-free source insertion and vacuum Z stays fixed. Add Δc_12 to the source leg. This new split is not a literal sequence of differences of normalized expectations.

For c_p≤1 and |z|,|Z|≥c_p, uniform bounds on the insertion numerators and raw Lipschitz leg estimates then yield c_p^-3 tuning/bulk and c_p^-2 source bounds. In the ΔZ term use (Z+z)/(z²Z²)=1/(z²Z)+1/(z Z²), so no upper bound on Z is needed for those powers. Uniform numerator bounds and raw estimates are still hypotheses; no G1/G2 proof from this reorganization.

Independent scalar issue: multiplying any truncated partition by exp(a_N s1s2) leaves the unmarked partition and scalar-free core unchanged while shifting the mixed connected derivative by a_N. Thus core estimates alone do not suppress Δc. A genuine uniform transport estimate before extracting the scalar can imply this if the scalar projection is fixed and uniformly bounded in the same source norm. The #182 document leaves source summability open. This is not a counterexample to the fixed Wilson observable.

Cold `python3 -I -B -W error packet/check.py | cmp - replay.txt`, 16 exact controls incl signed endpoints and zero normalized hybrids. No changes to other branch, physical verdict or score.
