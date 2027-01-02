# Exact incoming ordered CAR split into retained and frozen-mask channels

Status: source-level mathematical derivation and uncompiled FrozenMaskCAR candidate, paired with exact finite rational-matrix checks. This is a true all-state representation of incoming marks under the actual graft-centered transfer. It does not assert discarded channels vanish or give their normalized irrelevance.

## The correct incoming direction of the transmission matrices

Use the exact selected native matrices A=ticketT true and B=ticketT false and their actual Clad inverse identities: A*star(B)=star(B)*A=1, and by adjoint B*star(A)=star(A)*B=1. Here A,B are the same matrices as ACTUAL_OUTGOING_CAR, not raw gauge fields. For an incoming fine vector e, Fock.Quant.quant_create and quant_ann give

    quant(A) create(e) = create(A e) quant(A),
    quant(A) remove(e) = remove(B e) quant(A).

The second follows by applying quant_ann to remove(B e), since star(A) B=1. It is B rather than star(B) in this incoming direction. Both identities hold for arbitrary state, arbitrary e, not just relative letters of a selected projector.

Split A e or B e into its retained and discarded coordinate modes on Iota G. The retained one-particle subspace is the image of the actual injection f=patchQ G; its projection is hood G by Peaks.Mantle.lighthouse. The other sites/slots are the exact orthogonal complement. Complements are not identified with the physical chirality projection; both spin types are included. Expand linearly (anti-linearly for remove). The cross CAR of a retained and a discarded coordinate mode is exactly zero, so all retained letters may be moved to the left of all discarded letters at the cost of the Koszul sign (-1)^number of discarded-before-retained inversions. No contractions are lost in this step because the two coordinate sets are disjoint; repeated indices in each set preserve their original order.

## Exact all-state frozen-mask action

Write H_s=hoist(f,s), P_s=pailL(f,s)=H_s^*, with the actual initial s=reefS G true. For any disjoint frozen mask s' the same native hoist definition applies, and Deck f s' is automatic. Sedge.Flake.hoops says on a retained basis occupation t,

    H_s |t> = (ordered product of put(f i), i in t ascending) |s>.

Not an unsigned partial trace: each ordered creation gives its exact CAR orientation, even when f is not order-preserving. If j is discarded (j not in range f), put(j) and take(j) anticommute with every put(f i); after crossing the entire product they give the factor (-1)^|t|. Their action on |s> is the actual basis sign sigma(s,j)=(-1)^#{i in s:i<j}; it is zero for creation on existing j or removal on absent j, otherwise toggles j. Define coarse parity Gamma |t>=(-1)^|t| |t>. Therefore

    put(j) H_s = 0 if j in s, else sigma(s,j) H_(insert j s) Gamma;
    take(j) H_s = 0 if j not in s, else sigma(s,j) H_(erase j s) Gamma.

Taking the actual adjoint (Gamma self-adjoint, sigma real) yields the desired all-state identities

    P_s put(j) = 0 if j not in s,
                 sigma(s,j) Gamma P_(erase j s) otherwise;
    P_s take(j) = 0 if j in s,
                  sigma(s,j) Gamma P_(insert j s) otherwise.

The direction of mask update is opposite to a ket action, as it should be for a left frozen bra. These identities include native Fleet.branchX/chipsX zero cases and the two nonzero cases. FrozenMaskCAR contains the candidate underlying all-state entrywise proof via moving across the ordered hoist.

For an ordered discarded word of length l, recurse from its leftmost operator, updating the mask after each letter. If an invalid flip occurs the whole channel is zero. Otherwise multiply each successive exact sigma, toggle the actual bit, and obtain signed Gamma^l P_sfinal. No sign from a lost cross-contraction. A repeated discarded mode may toggle twice and return to the original mask, retaining its exact contact; it is not automatically zero. Each channel changes at most l frozen bits. The left-to-right mask recursion is distinct from the right-to-left action on an input ket, but follows directly from P_s L1 L2 and the adjoint identity.

## Complete ordered incoming expansion, including scaleZ

For the actual finite incoming mark with ordered letters O1...Ok in Iota G, first transform them to A e or B e as above. Expand in coordinate basis and split each term into retained prefix O_r1...O_rr (in their original relative order), and discarded suffix. The reordering sign is the exact inversion count. By Fleet.petals/rootsL,

    P_s (retained prefix) (discarded suffix) quant(A) psi
      = ± (corresponding coarse prefix) Gamma^l P_sfinal quant(A) psi,

or zero at a forbidden flip. Here the input psi is arbitrary, so in particular the original denZ after its exact cartsL relabel is allowed; no expansion of its occupied-state reference around the graft has occurred. Include the actual scalar c and scaleZ=z quant(Z). Gamma commutes with quant(Z) because every exterior power preserves degree. Passing the retained prefix through quant(Z) sends each coarse creation v to create(Z v), each coarse removal v to remove(star(Zinv) v), where Zinv=exp(+plankP) exactly. The scalar c,z is the same for all final masks: no normalization by a new occupied reference or a new Pfaffian is introduced.

Hence the exact incoming image is a finite sum of coarse ordered polynomials times parity acting on actual channel densities

    z c quant(Z) P_sfinal quant(A) psi.

Only sfinal=s is precisely the original Fire/scaleZ state. Even if sfinal=s, the parity/operator factors and contacts remain, rather than replacing the whole channel by unmarked propagation. For sfinal different, these are genuinely changed frozen-projection channels on the very same input state, same profile and conditional kernel.

## Quantitative coefficient control (not density-size control)

On the same eligible profile of ACTUAL_CROWN_WEIGHTED the absolute weighted column sums of A and B are <=C0 in the actual doubled fine home distance. Incoming removal coefficients are conjugate columns of B and have identical absolute bound. For a coordinate input the total absolute weighted expansion over all choices of retained/discarded coordinate modes is thus <=C0 per letter. For an ordered k-mark the product bound is C0^k. Reordering and toggling contribute unit signs or zero; they do not introduce a multiplicity factor. For retained letters the coarse scale transformation has the onsite column bound exp(q0/2) from ACTUAL_OUTGOING_CAR, with same actual Q. Therefore the combined weighted absolute coefficient sum is at most

    [C0 exp(q0/2)]^k.

This is independent of lattice dimension at fixed degree and eligible common legal domain. Each mask differs at most k bits and their locations are controlled by the same exponential weighted column sums: if at least one selected transformed coordinate lies farther than R from its originating insertion home, the omitted absolute coefficient sum is at most k exp(-a R) [C0 exp(q0/2)]^k (a union bound; weighted sum may give even smaller). No local state or overlap was divided. Enlarging the radius includes the true embedded coarse positions when using the actual home metric.

## Why this still does not close normalized incoming reconstruction

The norms of all signed hoist maps are 1 for any disjoint frozen mask (Sedge.Flake.hoistN); their adjoints are contractions. However quant(A) may have a many-body norm growing with volume, and c is the actual normalized fire scalar, not a volume-uniform bound proved here. Thus a uniform bound on absolute expansion coefficients is not automatically a uniform bound on physical channel expectations. A genuine native irrelevance result must bound the changed-mask channel scalar/marked norms, divided only by the same actual physical integrated vacuum normalization, using the original source density and its forest/large-field decomposition. For arbitrary denZ this cannot be inferred by the zero cases above: a single discarded put on a state having the complementary occupancy can have nonzero pail_s, explicitly verified in the finite matrix replay.

The exact outgoing CAR pullback can evaluate coarse marks on arbitrary original denZ; the exact incoming mask decomposition now gives a positive receiver for every fine mark with controlled coefficient tails, but it introduces genuine extra channels. No assertion is made that these channels are absent or are a different stochastic law. The remaining rare/large-field estimate is quantitative for the actual normalized joint read, not a probability of an all-link event or an assumed lower bound on determinant modulus.
