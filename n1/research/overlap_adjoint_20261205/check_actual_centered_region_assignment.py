"""Exact finite modular chart/assignment diagnostic; not a Lean replay."""
from itertools import product
cases=wrong=0
for L,M in product((3,5,7,9,27),(2,4,6,8)):
    N=L*M
    c=(L-1)//2
    for cut in range(N):
        shift=(cut+1-c)%N
        centered_cut=(cut-shift)%N
        assert centered_cut==(c-1)%N
        # Chosen actual declared set uses a physical native pad; signed
        # predecessor tests use the same positive stored start.
        physical_pad={x for x in range(N) if min(x,N-x)<=L//2}
        declared={(x+c)%N for x in physical_pad}
        for x in range(N):
            paper=(x+cut+1)%N
            centered=(paper-shift)%N
            assert centered==(x+centered_cut+1)%N
            assert (centered-centered_cut-1)%N==x
            assert (centered+shift-cut-1)%N==x
            assert ((centered-1)-centered_cut-1)%N==(x-1)%N
            assert (centered in declared)==(x in physical_pad)
            assert ((x+centered_cut+1)%N in declared)==(x in physical_pad)
            wrong+=((x+cut+1)%N in declared)!=(x in physical_pad)
            cases+=1
assert wrong>0
print(f"PASS {cases} exact native/centered decoding/assignment cases; old-cut mismatch {wrong}")
