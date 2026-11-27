import unittest
from fractions import Fraction as Q
from itertools import combinations
from cofactor_reference import (
    pf,bordered_insertion,undivided_row,undivided_signed_log,common_envelope,signed_log_view,ZeroEnvelope,
)
def blocks(*a):
    A=[[0]*(2*len(a)) for _ in range(2*len(a))]
    for k,p in enumerate(a):A[2*k][2*k+1]=p;A[2*k+1][2*k]=-p
    return A
def e(n,i):return [int(j==i) for j in range(n)]
def by_recursion(A):
    if not A:return Q(1)
    return sum((-1)**(j+1)*A[0][j]*by_recursion([[A[k][l] for l in range(1,len(A)) if l!=j]
              for k in range(1,len(A)) if k!=j]) for j in range(1,len(A)))
def perturb(A,i,j,h):
    x=[row.copy() for row in A];x[i][j]+=h;x[j][i]-=h;return x
class Exact(unittest.TestCase):
    def test_pf_pivot_and_recursion(self):
        for n in (2,4,6,8):
            A=[[0]*n for _ in range(n)]
            for i,j in combinations(range(n),2):
                if (i,j)!=(0,1):A[i][j]=Q(((i+3)*(j+5))%17-8,j+1);A[j][i]=-A[i][j]
            self.assertEqual(pf(A),by_recursion(A))
    def test_all_border_cofactors_match_exact_derivative(self):
        A=blocks(0,2,-3)
        A[0][2],A[2][0]=1,-1
        for i,j in combinations(range(6),2):
            delta=(pf(perturb(A,i,j,Q(1,5)))-pf(perturb(A,i,j,Q(-1,5))))/Q(2,5)
            self.assertEqual(bordered_insertion(A,e(6,i),e(6,j)),delta)
    def test_rank_defect_two_zero_weight_nonzero_insertion(self):
        for A,w in [(blocks(0,7),7),(blocks(0,2,-3),-6)]:
            n=len(A);u=e(n,0);v=e(n,1)
            row=undivided_row(A,[[(1,u,v)]])
            self.assertEqual(row,(0,w))
            logs=undivided_signed_log(A,[[(1,u,v)]])
            self.assertEqual((logs[0].sign,logs[0].log_abs),(0,None))
            self.assertEqual(logs[1].sign,1 if w>0 else -1)
            self.assertEqual(common_envelope([row]),(abs(w),((0,Q(w,abs(w))),)))
    def test_rank_defect_four_all_degree_two_cofactors_zero(self):
        A=blocks(0,0,3,5);n=len(A)
        marks=[[(1,e(n,i),e(n,j))] for i,j in combinations(range(n),2)]
        self.assertFalse(any(undivided_row(A,marks)))
        with self.assertRaises(ZeroEnvelope):common_envelope([undivided_row(A,marks)])
    def test_orientation_and_source_exchange(self):
        A=blocks(-2,3);u=[1,0,1,0];v=[0,1,0,2]
        n=4;s=[1,0,2,3]
        row=undivided_row(A,[[(1,u,v)]])
        self.assertEqual(row,(-6,-1))
        self.assertEqual(undivided_row(A,[[(1,u,v)]],source_orientation=-1),tuple(-x for x in row))
        self.assertEqual(undivided_row(A,[[(1,v,u)]]),(-6,1))
        B=[[A[i][j] for j in s] for i in s]
        self.assertEqual(undivided_row(B,[[(1,[u[i] for i in s],[v[i] for i in s])]]),tuple(-x for x in row))
    def test_common_nonzero_and_zero_rows_with_tiny_entry(self):
        tiny=Q(1,10**1000)
        w,a=common_envelope([(0,0),(0,-3),(2,-tiny)])
        self.assertEqual((w,a[1][1],sum(max(map(abs,r)) for r in a)),(5,Q(-3,5),1))
        lw,v=signed_log_view([(0,0),(0,-3),(2,-tiny)])
        self.assertEqual(v[0][0].sign,0)
        self.assertIsNone(v[0][0].log_abs)
        self.assertEqual(v[2][1].sign,-1)
        self.assertLess(v[2][1].log_abs,-1000)
        with self.assertRaises(ZeroEnvelope):common_envelope([(0,0),(0,0)])
    def test_strict_inputs(self):
        for A in ([[0]],[[0,1],[1,0]],[[False,1],[-1,0]],[[0,1.],[-1,0]]):
            with self.assertRaises((TypeError,ValueError)):pf(A)
        with self.assertRaises(ValueError):bordered_insertion(blocks(1),[1],e(2,1))
        with self.assertRaises(ValueError):undivided_row(blocks(1),[],source_orientation=0)
        with self.assertRaises(ValueError):common_envelope([(1,),()])

if __name__=="__main__":unittest.main(verbosity=2)

