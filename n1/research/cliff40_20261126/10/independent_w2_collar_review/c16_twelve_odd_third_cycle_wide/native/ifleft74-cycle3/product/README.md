# C16 actual third cycle: selected wide two-radius product

Actual twelve left odds, including f,g added to close the third loop, with 62 other left odds and exterior held. Five original source marks unchanged. Independent p1 real radial [-3/5,3/5] and p2 real radial [-4/5,-5/13], all p2 orientations and all unit source directions. Spectator p3/p4 radial factors remain separable in this cut. Not full left74 or native full168.

Compare at the same u1,u2 and source. The reference uses the actual new 12-odd closing bank, but only the extra arm's monopole profile at u2=-.6; the original p2→w→e arm still changes across the entire chart. Recompute full fused tensors (144,48,12) independently on 145/151, then both hemispheres, source reflection and 3 directed p1 panels. The p1=±.6 and p2=-.6 checks use separate native projectors on this same reference, with the reduced p2 F7 factor restored. All coefficients come from the new bank, not a previous sign bound.

Three transfer payments yield the true graph. First restore the common left-angular cutoff on the 12-odd reference, .056609577034. Second retain the new arm monopole but restore its true u2 shape via the all-V profile proof, .000007655401. Third restore all nonzero angular modes of the actual new arm, .484256664750. The final rational gate pays the outward rounded sum, with no orbital independence assumption.

Raw physical normalization: before integration, changing p1 from .6, rotating p2 from perpendicular, and shifting u2 from -.6 cost at most exp(49/5), exp(16/5), exp(126/65). The new corridor does not touch p1. Both true p2 live spokes have angular chord ≤8/5 each and radial speed≤5/3 each. Remaining p2 local profile exp(3ku) F3 F7 has log radial slope≤17/3, so combined radial change≤9×max(14/65)=126/65. Exact rational exponential guards imply Z ratio >1/3500000 against canonical pins with the same spectator radials. No assumed scalar normalization from the profile proof.

Replay from /tmp/c16-six.pPUqrn: reproduce canonical and profile using ../README.md. Build the original fused product binaries per ifleft74-loop2/product/README.md, then:
    clang++ -I . -std=c++17 -O3 -fno-fast-math -ffp-contract=off ifleft74-cycle3/product/mid-join.cpp -o ifleft74-cycle3/product/mid-join
    bash ifleft74-cycle3/product/run.sh
No Git, GPU or scores.
