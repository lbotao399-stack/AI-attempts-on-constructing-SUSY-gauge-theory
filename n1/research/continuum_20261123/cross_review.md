# Independent cross-review

**Reviewer: Codex positivity reviewer. Date: 23 November 2026.**

The following checks are independent mathematical reviews of the private
research notes. They do not certify a continuum existence theorem.

## Wilson admissibility rarity

Reviewed `continuum/admissibility_support.md` in full. No blocking error
found.

The conditional good-link set is an intersection of radius-r balls and
has diameter at most 2r. Left multiplication by an element at angle 3r
makes a disjoint Haar-preserving copy. Every changed incident plaquette
has angle below 4r, so the six-plaquette cost is bounded by

$$
 6(1-\cos4r)
 =12\varepsilon^2(1-\varepsilon^2/8)^2(1-\varepsilon^2/16)
 <1/75.
$$

The selected parallel-link graph has maximum degree six. Its independent
set contains at least the ceiling of the number of sites divided by
seven. Conditional factorization is exact because no plaquette contains
two selected links. The stated probability bound, logarithmic-coupling
condition, and Holder and entropy lower bounds all follow with the
displayed constants. The statement correctly restricts its conclusion
to global density or entropy transfer from the specified Wilson measures.

## Local restoration classification

Reviewed `restoration/conditional_restoration.md` and its
`symmetry_certificate.py`; replay succeeded. Checked independently the
Majorana axial identities, the counterterm and current tensor content,
and the dimension-nine-halves current-divergence/equation decomposition.
The SU(2) antisymmetric cubic color tensor and Grassmann symmetry are
consistent with the vanishing cubic spinor certificate.

The theorem remains explicitly conditional on nonperturbative continuum,
composite-insertion, and contact estimates. It does not infer those
estimates from perturbative power counting or positive finite-volume
normalization. No blocking error found.

## Native lift and separated chiral selection

Reviewed `restoration/separated_chirality.md` in full, including its
quaternionic SU(2) fundamental construction, real SO(3) adjoint
construction, and determinant-phase arguments. Independently checked the
constants 954, 1908, 23850, 47700, and 95832; the resolvent estimate;
the normalized-frame inequality; the uniform singular-value bound; and
the noncommutative orientation of the cocycle intertwining equation.

The comparison maps do define an orientation-preserving isomorphism of
the native reconstructed bundle with the adjoint of an actual SU(2)
bundle on the strengthened plaquette domain. The factor-four index
relation then follows on the flat spin four-torus.

The unnormalized Berezin equation-insertion argument is valid at zero
modes. The distinct-site assumption removes every contact term in the
difference of the ordinary and modified axial variations; repeated
ordinary variations preserve that assumption and exponentiate exactly.
Coincident insertions are correctly excluded. Both `lift_certificate.py`
and `chiral_selection.py` were independently replayed successfully.

No blocking error found. These are finite-cutoff geometric and algebraic
theorems under their explicit strengthened admissibility hypothesis.
