# A coherent Wilson–Majorana continuation of the fixed milestone map

The native four-corner calculation has a reviewed candidate score of 26.
Its new actual-domain variance and bad-link estimates do not yet supply
the complete connected source norm. This packet therefore also develops
the **already recorded** Wilson–Majorana route, whose prior score is 15.
No native point is added to that score.

The reason to examine this route is concrete: its existing positive
transfer construction controls physical local source insertions, while
the fine operator used below has a gap on **every** compact gauge field,
including rough fields. The gap holds in an interval containing zero
and slightly negative bare Wilson mass. It does not assume the physical
Dirac operator is invertible or that an interacting critical mass has
already been found.

## One common model throughout

* Gauge links: all compact `SU(2)` links, with probability Haar measure.
* Gauge weight: `exp[-beta sum_p(1-Re tr_2 U_p/2)]`, `beta>0`.
* Fermion: exactly one four-component adjoint Majorana field, Wilson
  parameter one, and bare dimensionless mass `|m| <= 1/2592`.
* Boundary prescription: three equal spatial periods with periodic
  spatial fermions, and antiperiodic temporal fermions, with periodic
  gauge links; temporal closure is the ordinary thermal trace. The
  previously proved zero-temperature and spatial-volume order of limits
  is retained. The operator estimates hold on more general boxes, but
  the common model and its current-channel table use these spatially
  cubic thermal boxes.
* Hopping parameter: `kappa=1/[2(m+4)]`, a compact subinterval of
  `0<kappa<1/6`. The exact constant fermion rescaling relating these
  conventions is retained in the partition function and in every source.
* Physical blocking: three-to-one ordered gauge-edge products and a
  coisometric covariant forest average over all 81 fine sites per cell.
  The normalized Majorana kernel has precision `3C` and mean
  `Q lambda/sqrt(3)`.
* A closed external center background is permitted for the exact A09
  transformation law. Positivity and physical normalization claims use
  the physical background equal to one; they are not asserted for every
  external twist.

All finite boxes used for blocking have periods divisible by three.
The time-oriented formulas label time by `0` and space by `1,2,3`;
formulas with four directions labeled `1,2,3,4` use `4` for that same
time direction. This is only an index relabeling.
No topological component, zero-mode-saturated coefficient, spinor, color,
or induced Grassmann degree is dropped.

## Exact proposed accounting

The following are **completion tests**, not automatic credits.

| Packet | Fixed milestones | Points | Required evidence |
|---|---|---:|---|
| Regulator identities | A08, A09 | 2 | Full Haar derivative identity; explicit center-background covariance and Wilson axial-breaking law |
| Fine operator | C01, C02, C03, C04 | 4 | Uniform all-field gap, locality, full determinant vertices/remainder, and complete source norm on one common complex domain |
| Exact blocking | C05, C06 | 2 | Correct Haar/Berezin normalization, physical dilation, all source coefficients, repeated contact covariance and transported axial breaking |
| Temporary mass | C08 | 1 | Actual physical partition lower bound and one cutoff-dependent auxiliary mass trajectory for every fixed source list |
| Actual coupling | C09 | 1 | Wilson gauge plus one Majorana one-loop logarithm and its actual compact-fiber matching |
| Joint norm | C10 | 1 | Product, contraction, conditional integration and rescaling bounds; zero scalar coefficient allowed |
| Current and full source variation | E01, E02, E04, E06 | 4 | Actual-symmetry channel classification, full local current defect, differentiated minors and the complete finite-source Ward functional |

If all of these statements pass independent scope review on this same
route, the unchanged map gives `15+2+4+2+1+1+1+4=30`.
Incomplete statements remain worth zero. In particular, no native
positivity claim, Wilson critical-mass trajectory, interacting continuum
limit, renormalized current or supercharge algebra follows from this
arithmetic.

The actual thermal coordinate group must be used in E01. The periodic
spatial and antiperiodic temporal spin structure is not invariant under
arbitrary exchanges of time and space, even though the bulk Wilson
stencil has hypercubic symmetry.
