import numpy as np

O = np.zeros((2, 2))
I = np.eye(2)
epsilon = np.array([[0, 1], [-1, 0]])
gamma0 = np.block([[I, O], [O, -I]])
pauli = [np.array([[0, 1], [1, 0]]), -1j * epsilon, np.diag([1, -1])]
gamma = [gamma0] + [
    np.block([[O, -1j * sigma], [1j * sigma, O]]) for sigma in pauli
]
C = np.block([[O, epsilon], [epsilon, O]])
gamma5 = gamma[0] @ gamma[1] @ gamma[2] @ gamma[3]
pin = [1j * gamma5 @ gm for gm in gamma]

basis=np.eye(3,dtype=int)
creation=[np.outer(basis[:,i+1],basis[:,0]) for i in range(2)]
ea=[sum(epsilon[j,i]*np.outer(basis[:,0],basis[:,j+1]) for j in range(2)) for i in range(2)]
O=np.array(creation+ea)
J=-C@gamma0
assert np.array_equal(O.transpose(0,2,1),np.einsum('ij,jkl->ikl',J,O))
assert np.array_equal(J.T,J) and np.array_equal(J@C,-gamma0)
out=[]
for e,o in ((2,1),(1,2)):
 def G(t):
  T=np.diag([e**t,o**t,o**t]);U=np.diag([e**(6-t),o**(6-t),o**(6-t)])
  return np.array([[np.trace(a@T@b@U) for b in O] for a in O])
 V=G(1); W=G(5)
 for i,S in enumerate(pin):
  assert np.array_equal(S@V@S.T,-W if i==0 else V)
 T=np.diag([e,o,o]);U=np.diag([e**5,o**5,o**5])
 p=np.array([np.trace(a@T@a.T@U) for a in O]);assert np.all(p>=0)
 val=np.trace(V@C)
 assert val==-(p[0]+p[1]-p[2]-p[3])
 out.append(int(val)); print('even/odd weights',e,o,'positive component squares',p.tolist(),'native scalar numerator',int(val))
assert out==[60,-60] or out==[-60,60]
