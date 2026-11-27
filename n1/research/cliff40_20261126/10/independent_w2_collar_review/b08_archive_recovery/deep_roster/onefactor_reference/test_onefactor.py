import sys,unittest
from pathlib import Path
from fractions import Fraction as Q
from itertools import combinations
import onefactor as f
sys.path.insert(0,str(Path(sys.argv.pop(1))))
from cofactor_reference import pf,bordered_insertion
def blok(*a):
 n=len(a)*2;A=[[0]*n for _ in range(n)]
 for k,p in enumerate(a):A[2*k][2*k+1]=p;A[2*k+1][2*k]=-p
 return A
def basis(n,j):return [int(i==j) for i in range(n)]
def congr(A):
 n=len(A)
 # Fixed exact shear/odd permutation: nontrivial off-canonical source layout.
 p=list(range(n));p[1],p[-1]=p[-1],p[1]
 P=[[Q(j==p[i])+Q((i+1)*(i+2),19) * (j==p[i+1]) if i+1<n else Q(j==p[i])
     for j in range(n)] for i in range(n)]
 return [[sum(P[i][k]*A[k][l]*P[j][l] for k in range(n) for l in range(n)) for j in range(n)] for i in range(n)]
class T(unittest.TestCase):
 def test_nonsingular_and_orientation(self):
  A=congr(blok(2,-3,5));F=f.factor(A)
  self.assertEqual(F.corank,0);self.assertEqual(F.vacuum,30);self.assertEqual(F.vacuum,pf(A))
  for i,j in combinations(range(6),2):
   self.assertEqual(F.insertion(basis(6,i),basis(6,j)),bordered_insertion(A,basis(6,i),basis(6,j)))
 def test_corank2_reuses_two_duals(self):
  for A in (blok(0,-3,5),congr(blok(0,3,-5)),congr(blok(0,-2))):
   n=len(A);F=f.factor(A);self.assertEqual(F.corank,2);self.assertEqual(F.vacuum,0)
   dual=F.corank2_dual();B=F.fast_corank2()
   self.assertEqual(len(dual),2)
   self.assertTrue(all(not any(sum(a*x for a,x in zip(row,u)) for row in A) for u in dual))
   self.assertTrue(any(B(basis(n,i),basis(n,j)) for i,j in combinations(range(n),2)))
   for i,j in combinations(range(n),2):
    u,v=basis(n,i),basis(n,j);exp=bordered_insertion(A,u,v)
    self.assertEqual(F.insertion(u,v),exp);self.assertEqual(B(u,v),exp);self.assertEqual(B(v,u),-exp)
 def test_corank4_and_high(self):
  for A in (congr(blok(0,0,3,5)),blok(0,0,0)):
   n=len(A);F=f.factor(A);self.assertGreaterEqual(F.corank,4)
   self.assertFalse(F.vacuum)
   self.assertTrue(all(F.insertion(basis(n,i),basis(n,j))==0 for i,j in combinations(range(n),2)))
   with self.assertRaises(ValueError):F.fast_corank2()
 def test_strict_negative_insertion(self):
  A=blok(0,-3,5);F=f.factor(A)
  self.assertEqual(F.fast_corank2()(basis(6,0),basis(6,1)),Q(-15))
  self.assertEqual(F.fast_corank2()(basis(6,1),basis(6,0)),Q(15))
 def test_source_mix(self):
  A=congr(blok(0,Q(2,7),Q(-1,11)));F=f.factor(A)
  u=[Q(j-3,7) for j in range(6)];v=[Q((j*j)%7-4,11) for j in range(6)]
  self.assertEqual(F.fast_corank2()(u,v),bordered_insertion(A,u,v))
 def test_strict_inputs(self):
  for A in ([],[[1,2],[2,3]],[[0,1.],[-1,0]]):
   with self.assertRaises((TypeError,ValueError)):f.factor(A)
if __name__=="__main__":unittest.main(verbosity=2)

