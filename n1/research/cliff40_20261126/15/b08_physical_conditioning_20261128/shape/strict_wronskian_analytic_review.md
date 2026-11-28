# Distinct internal AI review: strict complete physical Wronskian

28 November 2026. Human operator: Li Botao. Reviewer: ChatGPT,
GPT-6 Astra Pro, `/root`. Author reviewed: `/root/normalization`.
Input: `f368a97fba6afa57ba472e898fe71144a4a1aa5d`.

**Decision: accepted at the exact stated analytic scope.** The theorem
proves strict positivity of the original complete-current Wronskian on
the full original signed mass cap for every positive finite beta and
the stated periods/separations. Its separate commutator conclusion is
also supported. It does not itself supply an explicit cutoff lower
margin, a critical mass or trajectory. The review snapshot pins the
frozen proof, program, certificate, source registry and this review.

The coordinating reviewer identified exclusion of the polarized
Wronskian equality case as the target during development. The author
constructed the physical polynomial witness and complex-pole argument;
the physical-current agent checked the coherent coefficient, clover
and residue. Those contributions are disclosed in the proof. This is
a separately attributed full analytic/code review, not a claim that
the reviewer supplied no research guidance, external human refereeing
or formal verification.

## Exact analytic checks

I read the complete frozen proof, the original full-current spectral
identity, the complete physical-current differential expression and the
source transfer equations it imports. The nonnegative spectral sum has
exactly the two stated equality cases. At one occupied positive absolute
energy, equality of the folded cone bound forces every nonzero ordered
spinor matrix element into one common gamma-zero eigenspace; the real
coherent adjoint exchanges that eigenspace on reversal. This gives the
displayed polarized intertwining identity. At zero energy it gives
commutation. Degeneracies, zero-energy contributions and both thermal
orientations are retained.

The factor cancellation is valid on the physical Hilbert space. With
the complete middle first-order expression retained, the two marked
transfer products reduce first to v F times K times that expression,
and its opposite order. Multiplication by v F is smoothly bounded and
boundedly invertible on the real compact manifold. K is injective with
dense range. The differentiated smooth kernel makes both surviving
products bounded, allowing cancellation without applying an unbounded
inverse transfer to a physical vector.

The finite-polynomial preimage is an exact physical test vector. Fixed
link-degree spaces with the complete Fock fiber are finite dimensional
and K-invariant; every Wilson character coefficient is strictly
positive. Uniqueness makes the preimage gauge invariant. The actual
full convolution sends the resulting smooth section to a holomorphic
section on the complexified links. The proof correctly uses equality
of smooth physical vectors, full support of Haar measure and then the
one-variable identity theorem. It does not infer equality of arbitrary
unaveraged physical kernels.

The Polyakov-dressed curvature times one canonical creation row is a
physical polynomial section and vanishes along the entire flat complex
family. Every multiplication remainder in the full current, including
differentiated density and cubic terms, therefore vanishes on that
family as a product with that section. They are not omitted from the
operator. Both coherent source orders are evaluated: the vacuum matrix
element retains precisely the annihilation coefficient 2 kappa B^{-1};
the creation terms have zero vacuum overlap by exact fermion number.

I checked the four forward clover leaves, their four inverses, the
outgoing/incoming derivative factor, the vanishing other-direction
residues, and the dressed full-color trace. The Polyakov factor is
essential: the undressed trace cancels. The two charged constant spatial
modes give the claimed nonzero trace, and every other charged or neutral
momentum remains in the inverse and is regular at the specified root.
The full original output spinor matrix is injective on the two open
canonical test inputs. The resulting pole is therefore nonremovable.

The continuation treats real-link adjoints by their original polynomial
inverse formulas, not by conjugating the complex parameter. The pole
lies off the unit circle and inside the connected punctured plane where
the one-variable meromorphic expression can be compared to the entire
convolution. The identity theorem contradiction excludes every finite
polarization energy and both signs. No spectral-gap or physical field
restriction is used.

## Program replay and its limits

I inspected the complete verifier and ran:

    python3 -I -B continuation40p40/shape/verify_strict_physical_wronskian.py --check --output /workspace/scratch/6b268efce3cf/continuation40p40/shape/root_strictness_replay.json

It passed all 19 primary grouped exact checks and matched the frozen
certificate. The complete six-mode, 64-state noncommuting Gaussian
fixture checks coherent conjugation; it is not a model of the full
interacting lattice. The complete N=12 momentum enumeration at all
three stated mass values checks 5,184 color-momentum factors per value,
with the canonical spinor multiplicity retained. The all-period and
whole-cap assertions come from the written argument, not these finite
examples. This replay adds zero new primary checks.

The accepted lower-margin algorithm and actual-domain conditioning,
if separately proved, may use this strictness supplier. This review
alone does not complete B08.2.2.2 or award any score.

Publication formatting check: the author repaired one literal carriage
return in a spatial-product LaTeX label to its intended roman-text
notation. I checked the exact byte replacement; no mathematical content
or verifier code changed. The snapshot and independent frozen replay
were refreshed to the repaired proof and certificate before publication.
