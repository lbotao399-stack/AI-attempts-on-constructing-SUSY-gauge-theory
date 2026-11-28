# E07 G1: direct bounded heat-deficit receiver
Native selector pinned in 90d404f5, receipt Git blob 3232912ec753dd51ef0d25eff77bec50351eaad4, physical source H=RR† in a69bbdb8cc39236f6a5ffffcafbf7e89410715fa. Use the same actual AP/Gauss trace, no replacement probability. B_op=PB-P0 is an orthogonal projector onto the nontrivial selector. All independent link irrep projectors are central convolutions and commute with both left/right endpoint gauge actions, hence with exact Gauss, and act as identity in the Fock component. Spectral inequalities on link labels restrict to the physical space unchanged.

The unique nontrivial selector patterns have n2>=1, or n2=0 with n1=6 or 8. Thus directly
B_op <= sum_e (P_e,2 + P_e,1/6),
not via a bound on F'' and its cancellations. The coefficients 1 and 1/6 are individually sharp for the selector before the physical trace. In the full invariant unfluxed native trace, spatial translation and rotation reduce both sums to a fixed link trace times 648. This requires actual physical same-law symmetry, not a frozen exterior.

On a link representation n, use C_e=n(n+2) (equivalently four times the SU(2) Casimir). For the nontrivial selector C_tot=sum C_e is at least 8: a single n=2 has 8, and six n=1 have 18. Outside the selector do not claim this floor; single n=1 has 3. Therefore B_op<=C_tot/8 where the unbounded expectation is known finite. A cleaner bounded alternative for s>0 is
B_op <= (I-exp(-s C_tot))/(1-exp(-8s)).
Take s=log(2)/8. If a<=Tr[(P0-Pvac)H] denotes a certified lower bound, the sufficient directed gate is a>=10^(-183) d_hi and Tr[H(I-exp(-s C_tot))]<=a/27648, using true positive d=Tr HK. The heat multipliers are products of native link spectral heat multipliers inserted in the exact same H, not a reweighted ensemble for H. Use the positive difference as a single bounded insertion or certified raw trace interval difference. Do not assume it is small or replace a with total trace.

This receiver avoids Fock enumeration or an unbounded kinetic derivative in its statement. The actual heat-deficit value, retained projected mass and common normalizer remain to be computed; no G1 decision or proof credit. Exact tests check all supported pattern grades, sharp kinematical cases and rational spectral controls.
