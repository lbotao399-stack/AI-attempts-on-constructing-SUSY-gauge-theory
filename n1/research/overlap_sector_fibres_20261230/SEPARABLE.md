# Separability of the GoT Hilbert space

The declaration module `SpcClaim` imports only `VaClaim`. The entry module `SpcEnd` supplies the four results below.

* `SectorSeparable.tests` proves second countability of the full Schwartz space and constructs a countable family of compactly supported tests dense among compactly supported tests. The coordinates consist of weighted derivatives on each closed ball and the global Schwartz seminorms. Convergence on a ball gives the local estimate. The next higher weight gives uniform control outside a sufficiently large ball. Repeated currying proves second countability for the multilinear derivative spaces.
* `SectorSeparable.words` chooses countably many labels by taking the union of bases of the finite layers. The field energy estimate controls every fixed prefix and makes the next test slot continuous. Successive test approximation and label linearity put all compact words in the energy closure of the countable family. The family works at each energy order. Simultaneous convergence of one fixed approximating sequence across all orders is outside this statement.
* `SectorSeparable.total` needs norm totality of local vectors, field energy bounds and finite layers exhausting the label space. At order zero the span of the countable word family is dense, so the Hilbert space is separable. `SectorSeparable.hilbert` specializes this to the totality field of a mixed-vacuum seed.

The standalone argument has no vacuum uniqueness or separability hypothesis.
